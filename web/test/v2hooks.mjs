// Replays two actual unsigned local LiteSVM swaps with transfer hooks.
import assert from "node:assert/strict";
import { PublicKey } from "@solana/web3.js";
import { TOKEN_2022, ataOf } from "../src/amm.js";
import { hookChain } from "./v2-hook-fixture.mjs";
import * as V from "../src/v2client.js";

const amount=10000000n;
const pda=(program,prefix,mint)=>PublicKey.findProgramAddressSync([Buffer.from(prefix),mint.toBuffer()],program)[0];
async function load() {
  const state=hookChain(),{connection,program,pool,wallet}=state;
  const current=()=>V.fetchPool(connection,program,pool);
  const p=await current();
  const hook=p.infoA.authorities.transferHook;
  const val=pda(hook,"extra-account-metas",p.mintA);
  const counter=pda(hook,"counter",p.mintA);
  const build=(pool=p,dir=true)=>V.refreshSwapTx(connection,program,pool,wallet,dir,amount,1n,500);
  return {...state,current,p,hook,build,val,counter};
}
const {p,program,connection,wallet,build,hook,simulations}=await load();
assert(p.hooks && p.hookReview && !p.blocked);
assert.match(p.positionBlocked,/direct swaps/);
assert(p.warnings.some(w=>w.includes(hook.toBase58())));
assert.equal((await V.fetchPools(connection,program))[0].blocked,null);
const pair=await V.inspectPair(connection,p.mintA,p.mintB);
assert.match(pair.blocked,/Hook/);
assert.throws(()=>V.previewOpen(pair,{}),/Hook/);
assert.throws(()=>V.quoteAdd(p,10n,10n),/direct swaps/);
assert.throws(()=>V.swapTx(program,p,wallet,true,amount,1n),/refreshSwapTx/);
await assert.rejects(()=>V.positionTx(connection,program,p,wallet,null,{type:"new"}),/direct swaps/);
for (const dir of [true,false]) {
  const q=V.quoteSwap(p,dir,amount);
  const result=await build(p,dir);
  assert.equal(result.signers.length,0);
  assert.equal(result.hookSimulation.received,q.received);
  assert.equal(result.hookSimulation.spent,amount);
  assert.equal(result.size,780);
  const ix=result.tx.instructions.at(-1);
  assert.equal(ix.data[1],dir ? 0 : 1);
  assert.deepEqual([...ix.data.subarray(18)],[3,3]);
  const mints=dir ? [p.mintA,p.mintB] : [p.mintB,p.mintA];
  for (let i=0;i<2;i++) {
    const [extra,program,list]=ix.keys.slice(11+3*i);
    assert(extra.isWritable && !extra.isSigner && extra.pubkey.equals(pda(hook,"counter",mints[i])));
    assert(!program.isWritable && !program.isSigner && program.pubkey.equals(hook));
    assert(!list.isWritable && !list.isSigner && list.pubkey.equals(pda(hook,"extra-account-metas",mints[i])));
  }
  const [wire,options]=simulations.at(-1);
  assert.equal(options.sigVerify,false);
  assert.equal(options.replaceRecentBlockhash,true);
  assert.equal(options.minContextSlot,result.hookSimulation.slot);
  assert(!Buffer.from(wire,"base64").subarray(1,65).some(Boolean));
}
// A literal seed and a reference to Execute account 1 resolve the same
// counter PDA as the static public key in the test hook's real TLV.
{
  const {get,val,current,build,counter}=await load();
  const d=get(val).data;
  d[16]=1;
  d.fill(0,17,49);
  Buffer.from([1,7,...Buffer.from("counter"),3,1]).copy(d,17);
  const pool=await current();
  const tx=await build(pool);
  assert(tx.tx.instructions.at(-1).keys[11].pubkey.equals(counter));
}

for (const mutate of [
  (state,record)=>record.owner=TOKEN_2022,
  (state,record)=>record.data[0]^=1,
  (state,record)=>record.data[8]++,
  (state,record)=>record.data[12]=7,
  (state,record)=>record.data[16]=2,
  (state,record)=>record.data[16]=128,
  (state,record)=>record.data[49]=1,
  (state,record)=>record.data[50]=2,
  (state,record)=>{record.data[16]=1;record.data[17]=2;},
  (state,record)=>{record.data[16]=1;record.data[17]=3;record.data[18]=9;},
  ({get,hook})=>get(hook).executable=false,
]) {
  const state=await load();
  mutate(state,state.get(state.val));
  const fresh=await state.current();
  assert(fresh.blocked,"Unrecognized or malformed hook must stay blocked");
  assert.equal(V.quoteSwap(fresh,true,amount),null);
  assert.equal(state.simulations.length,0);
}

for (const attack of ["counter","program","source","wallet","vault","state","permission"]) {
  const state=await load(),{p,get,current,build,val,hook,counter,wallet}=state;
  const source=ataOf(wallet,p.mintA,TOKEN_2022);
  if (attack==="counter") get(counter).owner=TOKEN_2022;
  if (attack==="program") hook.toBuffer().copy(get(val).data,17);
  if (attack==="source") source.toBuffer().copy(get(val).data,17);
  if (attack==="wallet") wallet.toBuffer().copy(get(val).data,17);
  if (attack==="vault") p.vaultB.toBuffer().copy(get(val).data,17);
  if (attack==="state") get(source).data.writeUInt32LE(1,72);
  const fresh=await current();
  if (attack==="permission") get(val).data[50]=0;
  await assert.rejects(()=>build(fresh),/control|overlap|program addresses|token account|changed/);
  assert.equal(state.simulations.length,0);
}

for (const mutate of [
  r=>r.value.err={InstructionError:[2,{Custom:77}]},
  r=>r.context.slot--,
  r=>r.value.accounts.pop(),
  r=>r.value.accounts[0].owner=TOKEN_2022.toBase58(),
  (r,s)=>s.get(s.val).data[50]=0,
  (r,s)=>s.get(s.counter).data[0]++,
  (r,s)=>s.get(s.p.mintA).data[44]++,
  ...[0,1,2,3,4].map(index=>r=>{
    const a=r.value.accounts[index], b=Buffer.from(a.data[0],"base64");
    b[index ? 64 : 176]^=1;
    a.data[0]=b.toString("base64");
  }),
]) {
  const state=await load(), old=state.connection.simulateTransaction;
  state.connection.simulateTransaction=async (...args)=>{
    const r=await old(...args);
    mutate(r,state);
    return r;
  };
  await assert.rejects(()=>state.build(),/simulation failed|differ|changed/);
  assert.equal(state.simulations.length,1);
}
console.log("V2 hook order, source privileges, snapshots, simulation and monetary deltas passed");
