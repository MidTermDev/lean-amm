// No wallet or cluster. Exercise the exact route the review sends to a wallet.
import assert from "node:assert/strict";
import { address, program, owner, examplePool, serialize } from "./accounts.mjs";
import * as amm from "../src/amm.js";
import * as sp from "../src/stakepool.js";
import { parseUnits, plain, viaPools, routeRate, routeOutput, refreshTrade, freshPool } from "../src/trade.js";

for (const invalid of [""," ",".","-2","-0.01","1,0","1,000.4","e3","1e8","++5","3.1.0","Infinity","0.0000001","18446744073709.551616"]) {
  assert.equal(parseUnits(invalid, 6), null);
}
for (const n of [0n,1n,123n,1_234_567_899_991n, (1n<<64n) - 1n]) {
  for (const d of [0,2,6,9,18,255]) assert.equal(parseUnits(plain(n,d),d),n);
}
assert.equal(parseUnits(" 1.20000 ",2),120n);
assert.equal(parseUnits(".002",3),2n);
assert.equal(plain(1234567899999n,9),"1234.567899999");
assert.equal(amm.swapOut(1_000_000_000n, 4_000_000_000n, 10_000_000n, 30), 39486321n);
assert.equal(amm.atLeast(39486321n,50),39288889n);

const source=address(35), via=address(36),dest=address(37);
const p=examplePool(10,source,via);
const p2=examplePool(20,dest,via);
let state = [...serialize(p), ...serialize(p2)];
const connection = { async getMultipleAccountsInfo(keys,commitment) {
  assert.equal(commitment,"confirmed");
  assert.equal(keys.length,state.length);
  return state;
}};
const amount = 10_000_000n, slip=50;
const first={p,aToB:true,out:amm.poolSwapOut(p,true,amount)}, second={p:p2,aToB:false};
assert.equal(viaPools(first,{...second,aToB:true},50), null);
const best=viaPools(first,second,slip);
const q={best,amount,min:amm.atLeast(best.out,slip)};
assert.equal(best.mid,39288889n);
assert.equal(best.out,amm.poolSwapOut(p2,false,best.mid));
assert.equal(routeOutput(best,amount,slip,null), best.out);
assert.equal(await refreshTrade(connection,program,q,null),null);
const {tx} = amm.swap2Tx(program,p,true,p2,false,owner,amount,best.mid,q.min);
const legs = tx.instructions.filter(ix => ix.programId.equals(program));
assert.equal(legs.length,2);
for (const [leg,pool,direction,spend,minimum] of [[legs[0],p,0,amount,best.mid],[legs[1],p2,1,best.mid,q.min]]) {
  assert(leg.keys[1].pubkey.equals(pool.address));
  assert.equal(leg.data[1],direction);
  assert.equal(leg.data.readBigUInt64LE(2),spend);
  assert.equal(leg.data.readBigUInt64LE(10),minimum);
}
for (const modified of [
  [...serialize({...p,resB:2_000_000_000n}),...serialize(p2)],
  [...serialize(p),...serialize({...p2,resA:200_000_000n})],
  [...serialize(p),...serialize({...p2,fee:31})],
  [...serialize(p),...serialize({...p2,mintA:address(52)})],
  [...serialize(p),...serialize({...p2,auth:address(53)})],
  [...serialize(p),...serialize({...p2,decB:8})],
]) {
  state=modified;
  await assert.rejects(refreshTrade(connection,program,q,null), /Review a new quote/);
}
state=[...serialize({...p,resB:8_000_000_000n}), ...serialize({...p2,resA:600_000_000n})];
// More output at the first hop must not be used to prop up a now worse second leg.
await assert.rejects(refreshTrade(connection,program,q,null));
state=serialize(p);
assert.equal((await freshPool(connection,program,p)).resB,p.resB);
const direct={kind:"amm",p,aToB:true,decIn:6,decOut:6};
assert.equal(routeRate(direct,50,null),3.988);
assert(Math.abs(routeRate(best,50,null)-0.997**2*0.995)<1e-12);
assert(routeRate({...direct,p:{...p,resB:1n}},50,null)>0);
assert.equal(routeOutput(direct,amount,50,null),first.out);
await refreshTrade(connection,program,{best:direct,amount,min:first.out},null);
await assert.rejects(refreshTrade(connection,program,{best:direct,amount,min:0n},null));
for (const broken of [
  a => { a[0].owner = address(21); }, a => { a[1].data[45]=0; },
  a => { a[3].data[108]=2; }, a => { a[4].data.writeBigUInt64LE(0n,64); },
  a => { a[2].owner=amm.TOKEN_2022; }, a => { a[4].data.set(address(8).toBytes(),32); }
]) {
  state=serialize(p); broken(state);
  await assert.rejects(freshPool(connection,program,p));
}
// Sell only redeems the specified minimum. Unspent lSOL stays in the wallet.
const stake = {mint:via,supply:1_000_000n,totalLamports:1_100_000n,solWithdrawalFee:{numerator:1n,denominator:1000n}};
const sale = sp.sellQuote(stake,p,amount);
assert.equal(routeOutput({kind:"sell",p},amount,50,stake),sp.withdrawQuote(stake,best.mid));
assert(sale.out > routeOutput({kind:"sell",p},amount,50,stake));
console.log("Amounts, integer examples, both route legs, account rechecks and staking conversion passed.");
