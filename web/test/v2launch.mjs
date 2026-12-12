// Offline launch checks. Set V2_UI_LITESVM to the optional local fixture runner
// to simulate fresh unsigned Solana v1 packets against the actual program.
import assert from "node:assert/strict";
import { test } from "node:test";
import { createHash } from "node:crypto";
import { spawn } from "node:child_process";
import { once } from "node:events";
import { createInterface } from "node:readline";
import { PublicKey, SYSVAR_CLOCK_PUBKEY, Transaction } from "@solana/web3.js";
import { TOKEN, TOKEN_2022, METADATA_PROGRAM, ataOf } from "../src/amm.js";
import { V2_PROGRAM, V2_ENABLED, v2AtomicLaunch, v2LaunchPacket, v2LaunchV1 } from "../src/v2deployment.js";
import { TRUSTED } from "../src/tokens.js";
import { U64, previewOpen } from "../src/v2.js";
import { LSOL, USDC, USDT, WSOL, SUPPLY, readLaunchQuote, quoteFingerprint, launchTerms,
  launchMintTx, checkLaunchMint, launchPoolTx, atomicLaunchTx } from "../src/v2launch.js";
import { verifyLaunchSimulation } from "../src/v2simulation.js";
import { inspectV1, buildV1 } from "../src/v2wire.js";

const key = text => new PublicKey(createHash("sha256").update(text).digest());
const addr = k => k.toBase58();
const put = (buffer, offset, k) => k.toBuffer().copy(buffer, offset);
const program = new PublicKey(V2_PROGRAM), custom = key("custom quote");
let payer = key("public test wallet");
while (!PublicKey.isOnCurve(payer.toBytes())) payer = key(addr(payer));
const fields = {name:"Local test",symbol:"LOCAL",uri:"https://metadata.invalid/local.json"};
const terms = {
  supply:123_456_789_123n,virtualA:4321n,virtualB:2_500_000_000n,cliff:5_000_000n,
  schedule:1,periods:4n,frequency:60n,reduction:1_000_000n,activation:1_000_600n,lock:true,
};
const rent = async size => (size + 128) * 6960;
const record = (owner,data) => ({owner,data,executable:false});
const mintData = decimals => {
  const data=Buffer.alloc(82); data[44]=decimals; data[45]=1; return data;
};
function fixture(quote = custom, decimals = 8) {
  const data = mintData(decimals), clock = Buffer.alloc(40);
  clock.writeBigUInt64LE(100n); clock.writeBigInt64LE(1_000_000n,32);
  const rows = new Map([[addr(quote),record(TOKEN,data)],
    [addr(SYSVAR_CLOCK_PUBKEY), record(new PublicKey("Sysvar1111111111111111111111111111111111111"),clock)]]);
  function empty(mint) {
    const m=mintData(6), a=Buffer.alloc(165);
    m[0]=1; put(m,4,payer);
    put(a,0,mint); put(a,32,payer); a[108]=1;
    rows.set(addr(mint),record(TOKEN,m));
    rows.set(addr(ataOf(payer,mint,TOKEN)),record(TOKEN,a));
    return {m,a};
  }
  const connection={
    getMinimumBalanceForRentExemption:rent,
    async getMultipleAccountsInfo(keys,commitment) {
      assert.equal(commitment,"confirmed");
      return keys.map(k=>rows.get(addr(k)) ?? null);
    },
  };
  return {quote,data,clock,rows,empty,connection};
}

test("pinned quote mints match the picker and custom authorities remain visible", async () => {
  for (const [mint,symbol,decimals] of [[LSOL,"lSOL",9],[WSOL,"SOL",9],[USDC,"USDC",6],[USDT,"USDT",6]]) {
    assert.equal(TRUSTED[addr(mint)],symbol);
    const f=fixture(mint,decimals), info=await readLaunchQuote(f.connection,mint);
    assert.equal(info.decimals,decimals);
    f.data[44]++;
    await assert.rejects(()=>readLaunchQuote(f.connection,mint));
  }
  const f=fixture();
  f.data[0]=1; put(f.data,4,key("mint authority"));
  f.data[46]=1; put(f.data,50,key("freeze authority"));
  const info=await readLaunchQuote(f.connection,custom);
  assert.equal(info.decimals,8);
  assert(info.warnings.some(s=>s.includes(addr(custom))));
  assert(info.warnings.some(s=>s.includes(addr(key("mint authority")))));
  assert(info.warnings.some(s=>s.includes(addr(key("freeze authority")))));
  const fp=quoteFingerprint(info);
  f.data.writeBigUInt64LE(10n,36);
  assert.equal(quoteFingerprint(await readLaunchQuote(f.connection,custom)),fp);
  f.data[50]^=1;
  await assert.rejects(()=>readLaunchQuote(f.connection,custom,fp),/changed/);
});

test("invalid owners, token extensions, uninitialized mints and unexpected native controls fail closed", async () => {
  for (const change of [
    (row)=>row.owner=TOKEN_2022, (row)=>row.owner=key("other program"), (row)=>row.executable=true,
    (row)=>row.data=Buffer.alloc(165), (row)=>row.data[45]=0, (row)=>row.data[46]=2, (row)=>row.data[0]=2,
  ]) {
    const f=fixture();
    change(f.rows.get(addr(custom)));
    await assert.rejects(()=>readLaunchQuote(f.connection,custom));
  }
  for (const mint of [LSOL,WSOL]) for (const offset of [0,46]) {
    const f=fixture(mint,9);
    f.data[offset]=1; put(f.data,offset+4,key("unrecognized"));
    await assert.rejects(()=>readLaunchQuote(f.connection,mint),/settings/);
  }
  const lsol=fixture(LSOL,9);
  const [withdraw]=PublicKey.findProgramAddressSync([
    new PublicKey("FCYwiSDonugcEKUpMvAAuMiGhDErxG2kkLPMCkSFAYAM").toBuffer(),Buffer.from("withdraw"),
  ],new PublicKey("SPoo1Ku8WFXoNDMHPsrGSTSG1Y47rzgn41SLUNakuHy"));
  lsol.data[0]=1; put(lsol.data,4,withdraw);
  assert((await readLaunchQuote(lsol.connection)).mintAuthority.equals(withdraw));
});

test("raw supply, virtual reserves, activation and fee schedule enforce the program boundaries", async () => {
  const base=launchTerms(1n,500000n);
  assert.equal(base.sendA,SUPPLY);
  assert.equal(base.sendB,0n); assert.equal(base.virtualA,0n); assert.equal(base.schedule,0);
  for (const [b,a,s] of [[0n,0n,1n],[U64+1n,0n,1n],[1n,-1n,SUPPLY],[1n,1n,U64],[1n,0n,0n],[1n,0n,1n],[1n,0n,1]]) {
    assert.throws(()=>launchTerms(b,500000n,a,s));
  }
  for (const change of [{schedule:2},{schedule:0},{periods:0n},{periods:65536n},{frequency:0n},
    {frequency:U64},{reduction:0n},{reduction:1_125_001n},{activation:-1n},{dynamic:true},{compound:20}]) {
    assert.throws(()=>launchTerms(1n,5_000_000n,0n,SUPPLY,{...terms,...change}));
  }
  assert.equal(launchTerms(1n,5_000_000n,0n,SUPPLY,{...terms,reduction:1_125_000n}).schedule,1);
  const f=fixture();
  for (const activation of [999999n,3678401n]) {
    await assert.rejects(()=>launchMintTx(f.connection,payer,{...fields,...terms,quote:custom,activation}),/31 days/);
  }
});

function checkCreate(ix, quote) {
  assert(ix.programId.equals(program) && ix.keys[4].pubkey.equals(quote));
  assert(ix.keys[6].pubkey.equals(ataOf(ix.keys[2].pubkey,quote,TOKEN)));
  assert(ix.keys[11].pubkey.equals(ataOf(payer,quote,TOKEN)));
  assert(ix.keys.slice(12).every(k=>k.pubkey.equals(TOKEN)));
  assert.equal(ix.data.length,96);
  assert.deepEqual([...ix.data.subarray(2,8)],[2,1,1,0,0,0]);
  const values = [terms.cliff,terms.periods,terms.frequency,terms.reduction,terms.activation,
    terms.virtualA,terms.virtualB,terms.supply,0n];
  values.forEach((expected,i)=>assert.equal(ix.data.readBigUInt64LE(8+8*i),expected));
  assert(!ix.data.subarray(80).some(Boolean));
}

function legacyWire(draft) {
  return new Transaction({feePayer:payer,recentBlockhash:addr(PublicKey.default)})
    .add(...draft.tx.instructions).serialize({requireAllSignatures:false,verifySignatures:false});
}

test("atomic and compatibility packets use the reviewed mint, amounts, fee schedule and full position lock", async () => {
  for (const [quote,decimals] of [[LSOL,9],[WSOL,9],[USDC,6],[USDT,6],[custom,8]]) {
    const f=fixture(quote,decimals), expectedQuote=await readLaunchQuote(f.connection,quote);
    const params={...fields,...terms,quote,expectedQuote};
    const draft=await atomicLaunchTx(f.connection,program,payer,params,1000);
    const decoded=inspectV1(draft.wire), ix=decoded.instructions;
    assert(decoded.signatures.every(s=>!s.some(Boolean)));
    assert.equal(ix.length,16); assert(draft.size<=4096);
    assert(ix[4].keys[3].pubkey.equals(quote));
    assert.equal(ix[5].data.readBigUInt64LE(1),terms.supply);
    assert.deepEqual([...ix[6].data],[6,0,0]);
    checkCreate(ix[14],quote);
    const addresses=[3,1,5,6,7,8,9,10].map(i=>addr(ix[14].keys[i].pubkey));
    addresses.push(addr(ix[2].keys[0].pubkey));
    assert.equal(v2LaunchV1(Buffer.from(draft.wire),createHash,null,addresses),V2_ENABLED);
    const info={fee:null};
    const expected=previewOpen({clock:{unixTime:1_000_000n},infoA:info,infoB:info},
      launchTerms(terms.virtualB,terms.cliff,terms.virtualA,terms.supply,terms));
    assert.equal(ix[15].data.readBigUInt64LE(1),expected.liquidity);

    const setup=await launchMintTx(f.connection,payer,params);
    assert(setup.tx.instructions.at(-1).keys[3].pubkey.equals(quote));
    assert.equal(v2LaunchPacket(legacyWire(setup),createHash),V2_ENABLED);
    const {mint}=setup;
    f.empty(mint);
    const reviewed=await checkLaunchMint(f.connection,payer,mint,quote);
    const legacy=await launchPoolTx(f.connection,program,payer,
      {...params,mint,expectedQuote:quoteFingerprint(expectedQuote)},0,reviewed);
    const list=legacy.tx.instructions;
    assert(legacy.size<=1232);
    assert.equal(v2AtomicLaunch(legacyWire(legacy),createHash),V2_ENABLED);
    assert.equal(list[0].data.readBigUInt64LE(1),terms.supply);
    checkCreate(list.at(-2),quote);
    assert.equal(list.at(-1).data.readBigUInt64LE(1),expected.liquidity);
  }
});

test("the issuance and both virtual reserves keep all 64 bits of precision", async () => {
  const f=fixture(), amount=9_007_199_254_740_993n;
  const built=await atomicLaunchTx(f.connection,program,payer,
    {...fields,...terms,quote:custom,supply:amount,virtualA:amount+2n,virtualB:amount+4n});
  const ix=inspectV1(built.wire).instructions;
  assert.equal(ix[5].data.readBigUInt64LE(1),amount);
  assert.equal(ix[14].data.readBigUInt64LE(48),amount+2n);
  assert.equal(ix[14].data.readBigUInt64LE(56),amount+4n);
  assert.equal(ix[14].data.readBigUInt64LE(64),amount);
});

test("recovery refuses spent or redirected empty mints and quote changes at either approval", async () => {
  const mint=key("unfinished");
  for (const change of [
    ({m})=>m.writeBigUInt64LE(1n,36),({m})=>m[4]^=1,({m})=>m[46]=1,
    ({a})=>a[64]=1,({a})=>a[72]=1,({a})=>a[108]=2,({a})=>a[129]=1,({a})=>a[0]^=1,
  ]) {
    const f=fixture(); change(f.empty(mint));
    await assert.rejects(()=>checkLaunchMint(f.connection,payer,mint,custom));
  }
  const f=fixture(), expectedQuote=await readLaunchQuote(f.connection,custom);
  f.empty(mint); f.data[44]=7;
  const params={...fields,...terms,quote:custom,mint,expectedQuote};
  await assert.rejects(()=>launchMintTx(f.connection,payer,params),/changed/);
  await assert.rejects(()=>launchPoolTx(f.connection,program,payer,params),/changed/);
  await assert.rejects(()=>atomicLaunchTx(f.connection,program,payer,params),/changed/);
  f.data[44]=8;
  let reads=0;
  const original=f.connection.getMultipleAccountsInfo;
  f.connection.getMultipleAccountsInfo=async (keys,commitment)=>{
    if (keys.some(k=>k.equals(custom)) && ++reads===2) {
      f.data[0]=1; put(f.data,4,key("changed"));
    }
    return original(keys,commitment);
  };
  await assert.rejects(()=>atomicLaunchTx(f.connection,program,payer,params),/changed/);
});

function simulationRows(draft) {
  const {pool,position,mint,quote,quoteInfo,lock,preview:{terms:t,liquidity:l}}=draft;
  const mintRow=(decimals,supply)=>{
    const d=mintData(decimals); d.writeBigUInt64LE(supply,36); return d;
  };
  const token=(m,owner,balance)=>{
    const d=Buffer.alloc(165); put(d,0,m); put(d,32,owner);
    d[108]=1; d.writeBigUInt64LE(balance,64);
    if (m.equals(WSOL)) { d[109]=1; d.writeBigUInt64LE(2039280n,113); }
    return d;
  };
  const p=Buffer.alloc(1024),pos=Buffer.alloc(320);
  p.write("LEANAMM2");
  p.set([pool.bump,6,quoteInfo.decimals,1,0,1,t.schedule,0],8);
  for (const [offset,k] of [[16,mint],[48,quote],[80,pool.vaultA],[112,pool.vaultB],[144,pool.auth],[392,payer]]) put(p,offset,k);
  for (const [offset,n] of [[176,t.sendA],[192,t.virtualA],[200,t.virtualB],[208,l],[216,lock ? l : 0n],
    [288,t.cliff],[296,t.periods],[304,t.frequency],[312,t.reduction],[320,t.activation || 1_000_000n],[384,1n]]) {
    p.writeBigUInt64LE(n,offset);
  }
  p.writeUInt32LE(quoteInfo.flags,380);
  if (quoteInfo.authorities.freeze) put(p,584,quoteInfo.authorities.freeze);
  pos.write("LEANPOS2"); put(pos,8,pool.address); put(pos,40,position.nft);
  pos.writeBigUInt64LE(l,lock?80:72);
  const ix=inspectV1(draft.wire).instructions[2], meta=Buffer.alloc(65+ix.data.length);
  meta[0]=4; put(meta,1,payer); put(meta,33,mint); ix.data.copy(meta,65,1);
  return [
    record(TOKEN,mintRow(6,t.sendA)),record(program,p),
    record(TOKEN,token(mint,pool.auth,t.sendA)),{...record(TOKEN,token(quote,pool.auth,0n)),lamports:2039280},
    record(program,pos),record(TOKEN,mintRow(0,1n)),record(TOKEN,token(position.nft,payer,1n)),
    record(TOKEN,token(mint,payer,0n)),record(METADATA_PROGRAM,meta),
  ];
}

test("simulation checks the exact wire, token controls, native vault rent, reserves, schedule and issued amounts", async () => {
  for (const [quote,decimals] of [[WSOL,9],[USDC,6],[custom,8]]) {
    const f=fixture(quote,decimals);
    if (!quote.equals(WSOL)) { f.data[46]=1; put(f.data,50,key("freeze")); }
    const draft=await atomicLaunchTx(f.connection,program,payer,{...fields,...terms,quote});
    let mutate=()=>{};
    f.connection.simulateTransaction=async (_packet,config)=>{
      assert.equal(config.sigVerify,false); assert.equal(config.accounts.addresses.length,9);
      const rows=simulationRows(draft);
      mutate(rows);
      const accounts=rows.map(r=>({...r,owner:addr(r.owner),data:[r.data.toString("base64"),"base64"]}));
      return {context:{slot:101},value:{err:null,unitsConsumed:400000,accounts}};
    };
    const verify=()=>verifyLaunchSimulation(f.connection,draft,payer);
    assert.equal((await verify()).supply,terms.supply);
    for (const [i,offset] of [[0,36],[1,10],[1,14],[1,48],[1,176],[1,192],[1,200],[1,288],
      [1,296],[1,304],[1,312],[1,320],[1,380],[2,64],[3,109],[4,80]]) {
      mutate=rows=>rows[i].data[offset]^=1;
      await assert.rejects(verify,/simulation/);
    }
    if (quote.equals(WSOL)) {
      mutate=rows=>rows[3].lamports++;
      await assert.rejects(verify,/simulation/);
    }
    mutate=()=>{};
    const saved=draft.wire;
    for (const [i,offset] of [[5,1],[14,4],[14,40],[14,48],[14,64],[15,1]]) {
      const ix=inspectV1(saved).instructions;
      ix[i].data[offset]^=1;
      draft.wire=buildV1(payer,ix,0,600000);
      await assert.rejects(verify,/simulation/);
    }
    draft.wire=saved;
    f.data[0]=1; put(f.data,4,key("authority changed"));
    await assert.rejects(verify,/changed|settings/);
  }
});

test("LiteSVM preflights fresh custom and native quote launches without signatures", {
  skip: !process.env.V2_UI_LITESVM,
}, async () => {
  const runner=spawn(process.env.V2_UI_LITESVM,[],{stdio:["pipe","pipe","ignore"]});
  const exited=once(runner,"exit");
  const lines=createInterface({input:runner.stdout})[Symbol.asyncIterator]();
  async function ask(op,...args) {
    assert(["init","launch","get","sim1"].includes(op));
    runner.stdin.write(JSON.stringify([op,...args])+"\n");
    const row=await lines.next();
    assert(!row.done,"Local fixture runner stopped");
    return JSON.parse(row.value);
  }
  const connection={
    getMinimumBalanceForRentExemption:rent,
    async getMultipleAccountsInfo(keys) {
      const raw=await ask("get",keys.map(addr));
      return raw.map(r=>r ? {...r,owner:new PublicKey(r.owner),data:Buffer.from(r.data,"base64")} : null);
    },
    async simulateTransaction(packet,options) {
      assert.equal(options.sigVerify,false);
      const wire=packet.serialize();
      assert(inspectV1(wire).signatures.every(s=>!s.some(Boolean)));
      const result=await ask("sim1",Buffer.from(wire).toString("base64"),options.accounts.addresses);
      assert.equal(result.value.err,null);
      return result;
    },
  };
  try {
    const [id,,six]=await ask("init",addr(payer));
    assert.equal(id,V2_PROGRAM);
    for (const quote of [custom,new PublicKey(six),WSOL]) {
      await ask("launch",addr(payer),addr(quote));
      const expectedQuote=await readLaunchQuote(connection,quote);
      const draft=await atomicLaunchTx(connection,program,payer,
        {...fields,...terms,quote,expectedQuote,lock:!quote.equals(WSOL)});
      const result=await verifyLaunchSimulation(connection,draft,payer);
      assert.equal(result.supply,terms.supply);
      assert.equal(result.locked,draft.lock ? draft.preview.liquidity : 0n);
    }
  } finally {
    runner.stdin.end();
    await exited;
  }
});
