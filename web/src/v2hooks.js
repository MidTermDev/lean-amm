// Restricted Token-2022 Execute account resolution for direct v2 swaps.
// Layouts: spl-transfer-hook-interface::offchain, spl-tlv-account-resolution
// (ExtraAccountMeta, Seed), LeanAmmV2/Calls.lean and Program.lean.
// Reject requests outside the supported subset instead of guessing accounts.
import { PublicKey, SYSVAR_CLOCK_PUBKEY, Transaction, VersionedTransaction } from "@solana/web3.js";
import { Buffer } from "buffer";
import { TOKEN, TOKEN_2022, ATA, WSOL, ataOf } from "./amm.js";
import { readPool, feeRate } from "./v2.js";

const check = (ok, reason) => { if (!ok) throw Error(reason); };
const name = k => k.toBase58();
const pub = k => new PublicKey(k);
const ro = pubkey => ({pubkey,isWritable:false,isSigner:false});
const loader = pub("BPFLoaderUpgradeab1e11111111111111111111111");
const legacy = pub("BPFLoader2111111111111111111111111111111111");
const budget = pub("ComputeBudget111111111111111111111111111111");
const execute = Buffer.from([105,37,101,197,75,251,102,26]); // spl-transfer-hook-interface:execute
const snapshot = new WeakMap();
const capture = a => !a ? null : {owner:a.owner,executable:a.executable,data:Buffer.from(a.data)};
const stale = "Transfer-hook details changed. Refresh this pool and review it again.";
const malformed = "Unsupported transfer-hook account list.";
const alias = "Transfer-hook accounts overlap the wallet, a program or another account.";

// Only stable seed formats on the hook program itself. External-program
// references and data or amount-dependent addresses are deliberately blocked.
function hookSeeds(bytes, index) {
  const seeds = [];
  for (let at=0; at<32;) {
    const type = bytes[at++];
    if (!type) {
      check(!bytes.subarray(at).some(Boolean),malformed);
      break;
    }
    check(seeds.length < 15 && at<32,malformed);
    const arg = bytes[at++];
    if (type===1) {
      check(arg>0 && at+arg<=32,malformed);
      seeds.push(bytes.subarray(at,at+arg));
      at += arg;
    } else if (type===3) {
      check(arg<5+index,malformed);
      seeds.push(arg);
    } else throw Error("Transfer hook needs data-dependent accounts this client cannot resolve.");
  }
  check(seeds.length,malformed);
  return seeds;
}

function parseList(account,program) {
  check(account && !account.executable && account.owner.equals(program),
    "Missing transfer-hook account list or unexpected owner.");
  const bytes = Buffer.from(account.data);
  check(bytes.length>=16 && bytes.subarray(0,8).equals(execute),malformed);
  const n = bytes.readUInt32LE(12);
  check(n<=6,"Transfer hook exceeds the program’s eight extra accounts per transfer.");
  // One canonical Execute TLV entry only, including the count prefix.
  check(bytes.length===16+35*n && bytes.readUInt32LE(8)===4+35*n,malformed);
  const entries=[];
  for (let i=0; i<n; i++) {
    const at=16+35*i, kind=bytes[at], payload=bytes.subarray(at+1,at+33);
    check(bytes[at+33]===0,"Transfer hook requests an extra signer.");
    check(bytes[at+34]<=1,malformed);
    check(kind===0 || kind===1,"Transfer hook needs an external or data-dependent account.");
    entries.push({writable:!!bytes[at+34], key:kind ? null : pub(payload),
      seeds:kind ? hookSeeds(payload,i) : null});
  }
  return {entries,bytes};
}

const planOf = info => {
  const program = info.authorities.transferHook;
  if (!program) return null;
  const [list] = PublicKey.findProgramAddressSync([Buffer.from("extra-account-metas"),info.mint.toBuffer()],program);
  return {program,list};
};
const protectedKeys = p => [p.program,p.address,p.auth,p.mintA,p.mintB,p.vaultA,p.vaultB,
  TOKEN,TOKEN_2022,ATA,budget,PublicKey.default,SYSVAR_CLOCK_PUBKEY,loader,legacy];

function disable(pool,reason) {
  pool.warnings.push(reason);
  pool.blocked ||= reason;
}

export function trackHookPool(pool,records) {
  pool.hooks = !!(pool.infoA.authorities.transferHook || pool.infoB.authorities.transferHook);
  if (pool.hooks) {
    pool.positionBlocked = "This client supports transfer hooks only for direct swaps.";
    if (pool.mintA.equals(WSOL) || pool.mintB.equals(WSOL)) {
      disable(pool,"A temporary SOL account closes before the transfer-hook balance checks.");
    }
    if (!pool.blocked) snapshot.set(pool,{records:records.map(capture)});
  }
  return pool;
}

// Resolve each program and validation PDA once per batch. An unsupported hook
// must not prevent discovery of unrelated pools. The wallet-specific check
// below repeats these reads alongside every mint, vault and requested account.
export async function inspectPoolHooks(connection,pools) {
  const pending = pools.filter(p=>snapshot.has(p));
  for (let at=0; at<pending.length; at+=24) {
    const group=pending.slice(at,at+24);
    const keys=new Map();
    let minContextSlot=0;
    for (const p of group) {
      const plans = [planOf(p.infoA),planOf(p.infoB)];
      snapshot.get(p).plans=plans;
      minContextSlot=Math.max(minContextSlot,Number(p.clock.slot));
      for (const plan of plans) if (plan) {
        for (const k of [plan.program,plan.list]) keys.set(name(k),k);
      }
    }
    let rows;
    try {
      const raw=await connection.getMultipleAccountsInfo([...keys.values()],{commitment:"confirmed",minContextSlot});
      rows=new Map([...keys.keys()].map((k,i)=>[k,raw[i]]));
    } catch {
      for (const p of group) disable(p,"Could not verify transfer-hook programs and account lists.");
      continue;
    }
    for (const p of group) {
      try {
        const forbidden=new Set(protectedKeys(p).map(name));
        const {plans}=snapshot.get(p);
        for (const plan of plans) if (plan) {
          const program=rows.get(name(plan.program));
          check(!forbidden.has(name(plan.program)) && !forbidden.has(name(plan.list)),alias);
          check(program?.executable===true && (program.owner.equals(loader) || program.owner.equals(legacy)),
            "Transfer hook is missing or uses an unsupported loader.");
          const {entries,bytes}=parseList(rows.get(name(plan.list)),plan.program);
          Object.assign(plan,{entries,bytes,executable:capture(program)});
        }
        p.hookReview=plans.map(plan=>plan ? name(plan.program)+"."+plan.bytes.toString("base64") : "").join("/");
        p.warnings.push("Transfer hooks can refuse this swap. Review the simulated amounts before signing.");
      } catch (e) {
        disable(p,e.message || malformed);
      }
    }
  }
}

function resolve(plan,source,mint,destination,authority) {
  if (!plan) return [];
  const base=[source,mint,destination,authority,plan.list], metas=[];
  for (const row of plan.entries) {
    const pubkey=row.key || PublicKey.findProgramAddressSync(
      row.seeds.map(s=>typeof s==="number" ? base[s].toBuffer() : s),plan.program)[0];
    check(!PublicKey.isOnCurve(pubkey.toBytes()),"Only hook-owned program addresses are supported.");
    base.push(pubkey);
    metas.push({pubkey,isSigner:false,isWritable:row.writable});
  }
  return [...metas,ro(plan.program),ro(plan.list)];
}

function same(a,b) {
  return !a && !b || !!a && !!b && a.owner.equals(b.owner) && a.executable===b.executable &&
    Buffer.from(a.data).equals(Buffer.from(b.data));
}

const invalidToken = "Cannot verify this token account for a transfer-hook swap.";
function tokenAccount(row,info,holder) {
  check(row && !row.executable && row.owner.equals(info.program),invalidToken);
  const bytes=Buffer.from(row.data);
  check(bytes.length>=165 && (bytes.length===165 || info.program.equals(TOKEN_2022) && bytes[165]===2) &&
    pub(bytes.subarray(0,32)).equals(info.mint) && pub(bytes.subarray(32,64)).equals(holder) &&
    bytes[108]===1 && !bytes.readUInt32LE(72) && !bytes.readUInt32LE(109) && !bytes.readUInt32LE(129) &&
    !bytes.readBigUInt64LE(121),invalidToken);
  const balance=bytes.readBigUInt64LE(64);
  bytes.fill(0,64,72);
  // Allow only known passive account extensions. Zero balance and withheld
  // fields to compare every other account byte across simulation.
  let withheld=0n;
  const seen=new Set();
  for (let at=166; at<bytes.length;) {
    if (!bytes.subarray(at).some(Boolean)) break;
    check(at+4<=bytes.length,invalidToken);
    const t=bytes.readUInt16LE(at), size=bytes.readUInt16LE(at+2);
    at+=4;
    check(!seen.has(t) && at+size<=bytes.length,invalidToken);
    seen.add(t);
    if (t===2 && size===8) {
      withheld=bytes.readBigUInt64LE(at);
      bytes.fill(0,at,at+8);
    } else if (t===8 || t===11 || t===15) check(size===1 && bytes[at]===0,invalidToken);
    else check((t===7 || t===27) && size===0,invalidToken);
    at+=size;
  }
  check((!info.fee || seen.has(2)) && (!info.authorities.transferHook || seen.has(15)),invalidToken);
  return {balance,withheld,bytes};
}

function checkClock(info,pool,minimum) {
  check(info?.owner?.toBase58()==="Sysvar1111111111111111111111111111111111111" && info.data.length===40,stale);
  const clock=Buffer.from(info.data), slot=clock.readBigUInt64LE(0);
  check(slot>=minimum && slot<=BigInt(Number.MAX_SAFE_INTEGER) && clock.readBigUInt64LE(16)===pool.clock.epoch &&
    feeRate(pool,pool.byTime ? clock.readBigInt64LE(32) : slot)===pool.rate,stale);
  return Number(slot);
}

export async function resolveHookSwap(connection,pool,user,aToB) {
  const state=snapshot.get(pool);
  check(state?.plans && pool.hookReview && !pool.blocked,stale);
  const {plans,records}=state;
  const userA=ataOf(user,pool.mintA,pool.progA), userB=ataOf(user,pool.mintB,pool.progB);
  const keys=[pool.address,pool.mintA,pool.mintB,pool.vaultA,pool.vaultB,SYSVAR_CLOCK_PUBKEY,userA,userB];
  const used=new Set([...protectedKeys(pool),user].map(name));
  const programs=new Set(plans.filter(Boolean).map(p=>name(p.program)));
  for (const id of [name(userA),name(userB),...programs]) {
    check(!used.has(id),alias);
    used.add(id);
  }
  const extras=[];
  const owners=[];
  for (let i=0; i<2; i++) {
    const plan=plans[i], mint=keys[1+i], vault=keys[3+i], account=keys[6+i];
    const input=aToB===(i===0);
    const metas=resolve(plan,input?account:vault,mint,input?vault:account,input?user:pool.auth);
    extras.push(metas);
    if (!plan) continue;
    for (const {pubkey} of metas.slice(0,-2)) {
      check(!used.has(name(pubkey)),alias);
      used.add(name(pubkey));
      owners.push({index:keys.length,program:plan.program});
      keys.push(pubkey);
    }
    check(!used.has(name(plan.list)),alias);
    used.add(name(plan.list));
    plan.offset=keys.length;
    keys.push(plan.program,plan.list);
  }
  const raw=await connection.getMultipleAccountsInfo(keys,{commitment:"confirmed",minContextSlot:Number(pool.clock.slot)});
  const before=raw.map(capture);
  const slot=checkClock(before[5],pool,pool.clock.slot);
  check(records.every((row,i)=>same(row,before[i])),stale);
  for (const plan of plans) if (plan) {
    check(same(before[plan.offset],plan.executable) &&
      parseList(before[plan.offset+1],plan.program).bytes.equals(plan.bytes),stale);
  }
  for (const {index,program} of owners) {
    const row=before[index];
    check(row && !row.executable && row.owner.equals(program),
      "Transfer hooks may only use accounts their own program controls.");
  }
  // Align account order with the swap instruction, regardless of direction.
  const indices=aToB ? [0,3,4,6,7] : [0,4,3,7,6];
  const [fi,fo]=aToB ? [pool.infoA,pool.infoB] : [pool.infoB,pool.infoA];
  const accounts=indices.map(i=>keys[i]);
  const infos=[fi,fo,fi,fo], holders=[pool.auth,pool.auth,user,user];
  const tokens=indices.slice(1).map((i,j)=>j===3 && !before[i] ? null : tokenAccount(before[i],infos[j],holders[j]));
  return {extras:aToB ? extras : extras.reverse(),slot,accounts,tokens,infos,holders,keys,before};
}
const failed = "Hook simulation failed. Check the balance, token controls and quote.";
const unexpected = "Simulated token balances differ from the reviewed swap.";

function simulatedAccount(account) {
  check(account?.executable===false && typeof account.owner==="string" && Array.isArray(account.data) &&
    account.data.length===2 && account.data[1]==="base64" && typeof account.data[0]==="string",failed);
  const data=Buffer.from(account.data[0],"base64");
  check(data.toString("base64")===account.data[0],failed);
  return {owner:pub(account.owner),executable:false,data};
}

function verifyBooks(row,pool,quote,amount,aToB,before) {
  check(row.owner.equals(pool.program),failed);
  const p=readPool(row.data,pub);
  for (const [from,to] of [[0,176],[192,224],[288,344],[376,1024]]) {
    check(row.data.subarray(from,to).equals(before.subarray(from,to)),unexpected);
  }
  for (const side of ["a","b"]) {
    const index=side==="a" ? "accA" : "accB";
    const delta=(side==="a")===aToB ? amount-quote.inputFee : -quote.sent;
    const feeSide=quote.feeMint.equals(pool[side].mint);
    const lp=feeSide ? quote.lp : 0n, protocol=feeSide ? quote.protocol : 0n;
    check(p[side].reserve===pool[side].reserve+delta-lp-protocol &&
      p[side].owed===pool[side].owed+lp && p[side].protocol===pool[side].protocol+protocol &&
      p[index]===BigInt.asUintN(128,pool[index]+((lp<<64n)/pool.liquidity)),unexpected);
  }
}

// Simulate exactly the page's instructions without collecting signatures.
// Compare each balance and the pool's actual reserves and fee accounting,
// then read the same pre-state again at or beyond the simulation's slot.
export async function simulateHookSwap(connection,pool,draft,state,amount,aToB) {
  const {tx,quote}=draft;
  const probe=new Transaction({feePayer:tx.feePayer,recentBlockhash:PublicKey.default.toBase58()})
    .add(...tx.instructions);
  const packet=new VersionedTransaction(probe.compileMessage());
  check(!draft.signers.length && packet.signatures.length===1 && packet.serialize().length===draft.size,failed);
  let response;
  try {
    response=await connection.simulateTransaction(packet,{
      commitment:"confirmed",sigVerify:false,replaceRecentBlockhash:true,minContextSlot:state.slot,
      accounts:{encoding:"base64",addresses:state.accounts.map(name)},
    });
  } catch { throw Error(failed); } // Do not surface RPC internals or hook logs.
  const slot=response?.context?.slot, value=response?.value;
  check(value?.err===null && Number.isSafeInteger(slot) && slot>=state.slot &&
    Array.isArray(value.accounts) && value.accounts.length===5,failed);
  const [poolAfter,...rows]=value.accounts.map(simulatedAccount);
  verifyBooks(poolAfter,pool,quote,amount,aToB,Buffer.from(state.before[0].data));
  const changes=[amount-quote.inputFee,-quote.sent,-amount,quote.received];
  const withheld=[quote.inputFee,0n,0n,quote.outputFee];
  for (let i=0; i<4; i++) {
    const after=tokenAccount(rows[i],state.infos[i],state.holders[i]), before=state.tokens[i];
    check(after.balance===(before?.balance ?? 0n)+changes[i] &&
      after.withheld===(before?.withheld ?? 0n)+withheld[i] &&
      (!before || after.bytes.equals(before.bytes)),unexpected);
  }
  const after=await connection.getMultipleAccountsInfo(state.keys,{commitment:"confirmed",minContextSlot:slot});
  checkClock(after[5],pool,BigInt(slot));
  check(state.before.every((row,i)=>i===5 || same(row,after[i])),stale);
  return {slot,spent:amount,received:quote.received};
}
