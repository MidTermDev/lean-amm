// Run with node web/test/v2curve.mjs. No browser, wallet or RPC is needed.
import assert from "node:assert/strict";
import { CURVE_PRESETS, launchCurve, previewBuy, targetCurve } from "../src/v2curve.js";
import { readPool, U64 } from "../src/v2.js";
import { wireFixture } from "./v2-wire-fixture.mjs";

const opts={fdv:5_000_000_000n,quoteDecimals:6,cliff:3_000_000n};
const S=1_000_000_000_000_000n,D=1_000_000_000n;
const ceil=(n,d)=>(n+d-1n)/d;

// Independent replay of Program.swapIn with zero real quote reserve, static
// fees, no compounding, no transfer fees and no intervening transactions.
function oracle(c,paid) {
  if (paid<=0n || paid>U64) return null;
  const t=c.terms, rate=t.cliff;
  const total=ceil(paid*rate,D);
  const net=paid-total;
  if (net<=0n || t.virtualB+net>U64) return null;
  const sold=(t.sendA+t.virtualA)*net/(t.virtualB+net);
  if (!sold || sold>=t.sendA) return null;
  const protocol=rate<5_000_000n?rate/2n:rate<=10_000_000n?2_500_000n:2_500_000n+(rate-10_000_000n)/10n;
  const protocolFee=ceil(paid*protocol,D);
  return {sold,paid,fee:total,net,protocolFee,lpFee:total-protocolFee,remaining:t.sendA-sold,
    soldBps:Number(sold*10_000n/t.sendA),fdv:t.sendA*(t.virtualB+net)/(t.sendA+t.virtualA-sold)};
}
function checkTrade(c,paid) {
  const expected=oracle(c,paid);
  const actual=previewBuy(c,paid);
  if (!expected) { assert.equal(actual,null); return; }
  for (const [field,val] of Object.entries(expected)) assert.equal(actual[field],val,field);
  assert.equal(actual.lpFee+actual.protocolFee+actual.net,paid);
  assert.equal(actual.sold+actual.remaining,c.supply);
  assert(actual.remaining>0n && actual.net>0n);
  assert.match(actual.price,/^\d+(\.\d+)?$/);
  assert.match(actual.multiple,/^\d+(\.\d+)?$/);
  assert.notEqual(actual.price,"0");
}
function checkCurve(c) {
  const {terms,supply,virtualA,virtualB,fdv,minPaid,maxPaid}=c;
  assert.equal(terms.sendA,supply);
  assert.equal(terms.sendB,0n);
  assert.equal(terms.mode,1);
  assert(!terms.adjustable && terms.byTime);
  assert(c.liquidity>=1000n && c.liquidity<=U64);
  assert.equal(c.actualFdv,fdv);
  const a=supply+virtualA;
  assert(a<=U64 && virtualB<U64 && virtualB>0n);
  assert(virtualB*supply>=fdv*a && (virtualB-1n)*supply<fdv*a);
  assert(minPaid<=maxPaid && maxPaid<=U64);
  assert.equal(oracle(c,minPaid-1n),null);
  assert.equal(oracle(c,maxPaid+1n),null);
  assert.equal(c.minSold,oracle(c,minPaid).sold);
  assert.equal(c.remaining,oracle(c,maxPaid).remaining);
  for (const paid of [0n,1n,minPaid-1n,minPaid,minPaid+1n,(minPaid+maxPaid)/2n,maxPaid,maxPaid+1n,U64,U64+1n])
    checkTrade(c,paid);
  assert.equal(c.samples[0].price,c.startPrice);
  assert.equal(c.samples[0].multiple,"1");
  assert.equal(c.samples[0].paid,0n);
  assert.equal(c.samples[0].remaining,supply);
  for (const {targetBps,...sample} of c.samples.slice(1)) {
    assert.deepEqual(sample,previewBuy(c,sample.paid));
    checkTrade(c,sample.paid);
    const target=ceil(BigInt(targetBps)*supply,10_000n);
    assert(sample.sold>=target);
    assert((oracle(c,sample.paid-1n)?.sold??0n)<target);
  }
  if (!virtualA) assert.equal(c.ceiling,null);
  else {
    assert.equal(c.ceiling.fdv,a*virtualB*supply/(virtualA*virtualA));
    assert.equal(previewBuy(c,c.ceiling.paid),null);
    assert(c.ceiling.paid>maxPaid);
  }
}

// A recorded full, locked v1-format launch in local LiteSVM.
// Verify that the default curve exactly recreates these v2 pool terms.
const raw=wireFixture.accounts[1], data=Buffer.alloc(raw.length);
Buffer.from(raw.data,"base64").copy(data);
const captured=readPool(data,x=>Buffer.from(x));
const existing=launchCurve({fdv:10_000_000_000n,quoteDecimals:9,cliff:3_000_000n});
assert.equal(existing.terms.sendA,captured.a.reserve);
assert.equal(existing.terms.sendB,captured.b.reserve);
assert.equal(existing.terms.virtualA,captured.a.virtual);
assert.equal(existing.terms.virtualB,captured.b.virtual);
assert.equal(existing.terms.cliff,captured.cliff);
assert.equal(existing.terms.mode,captured.mode);
assert.equal(existing.liquidity,captured.liquidity);
assert.equal(existing.decimals,captured.a.decimals);
assert.equal(existing.quoteDecimals,captured.b.decimals);
assert.equal(existing.startPrice,"0.00000001");
checkCurve(existing);

assert.deepEqual(CURVE_PRESETS.map(p=>p.id),["classic","balanced","gentle"]);
const [classic,balanced,gentle]=CURVE_PRESETS.map(p=>launchCurve({...opts,preset:p.id}));
for (const c of [classic,balanced,gentle]) {
  checkCurve(c);
  assert.equal(c.startPrice,"0.000005");
  assert.equal(c.warning,"");
  assert.equal(c.protocolRate,1_500_000n);
  assert.deepEqual(c.samples.map(s=>s.targetBps),[0,1000,2500,5000,7500,9000]);
}
assert.equal(balanced.virtualA,S);
assert.equal(balanced.virtualB,2n*opts.fdv);
assert.equal(balanced.ceiling.multiple,"4");
assert.equal(gentle.virtualA,4n*S);
assert.equal(gentle.ceiling.multiple,"1.5625");
assert.equal(gentle.ceiling.price,"0.0000078125");
assert.equal(classic.samples[3].net,opts.fdv);
assert.equal(classic.samples[3].sold,S/2n);
assert.equal(classic.samples[3].fdv,4n*opts.fdv);
assert.equal(classic.samples[3].multiple,"4");
assert.equal(classic.samples[3].paid,5_015_045_136n);
assert(classic.samples[3].paid>balanced.samples[3].paid && balanced.samples[3].paid>gentle.samples[3].paid);
for (const c of [balanced,gentle]) {
  assert.equal(c.maxPaid+1n,c.ceiling.paid);
  assert(c.remaining>0n);
}

// The target is a single gross spend, not the net quote left in reserves.
const target=targetCurve({...opts,soldBps:5000,paid:4_000_000_000n});
checkCurve(target);
assert.equal(target.preset,"custom");
assert.equal(target.target.sold,S/2n);
assert.equal(target.target.net,3_988_000_000n);
assert.equal(target.target.protocolFee,6_000_000n);
assert.equal(target.target.lpFee,6_000_000n);
assert.deepEqual(previewBuy(target,target.target.paid),target.target);
assert.deepEqual(launchCurve({...opts,virtualA:target.virtualA}).terms,target.terms);
assert.equal(targetCurve({...opts,soldBps:5000,paid:classic.samples[3].paid}).virtualA,0n);
const quarter=targetCurve({...opts,soldBps:2500,paid:classic.samples[2].paid});
assert.equal(quarter.target.soldBps,2500);
assert(quarter.target.sold>S/4n && quarter.target.sold-S/4n<S/10000n);
assert.match(quarter.warning,/slightly more/);

for (const c of [
  launchCurve({...opts,fdv:1n}),
  launchCurve({...opts,fdv:1n,preset:"gentle"}),
  launchCurve({...opts,fdv:U64-1n,virtualA:0n,supply:U64}),
  launchCurve({...opts,quoteDecimals:255,decimals:0}),
  launchCurve({...opts,quoteDecimals:0,decimals:18,cliff:890_000_000n}),
  launchCurve({...opts,supply:1000n,decimals:0,fdv:1000n,quoteDecimals:0}),
  launchCurve({...opts,supply:U64/3n,virtualA:U64/2n,cliff:500_000n}),
]) checkCurve(c);
assert.match(launchCurve({...opts,fdv:1n,preset:"balanced"}).warning,/limits/);
assert.equal(previewBuy(classic,10),null);
for (const change of [
  {fdv:0n},{fdv:-1n},{fdv:1},{fdv:U64},{fdv:U64+1n},{fdv:U64/2n+1n,preset:"balanced"},
  {fdv:U64-1n},{cliff:499999n},{cliff:890000001n},{cliff:1.25},
  {quoteDecimals:256},{quoteDecimals:1.1},{decimals:-1},{supply:1n},{supply:U64+1n},
  {virtualA:-1n},{virtualA:U64-S+1n},{virtualA:1},{preset:"manual"},{preset:"custom"},
  {supply:100n,fdv:1n},
]) assert.throws(()=>launchCurve({...opts,...change}));
for (const change of [
  {soldBps:0},{soldBps:10000},{soldBps:100.5},{paid:0n},{paid:U64+1n},
  {paid:2_000_000_000n},{paid:6_000_000_000n},{paid:1n},{paid:1},{soldBps:9999,supply:100n},
]) assert.throws(()=>targetCurve({...opts,paid:4_000_000_000n,soldBps:5000,...change}));

// Cross decimal scales, fee boundaries, supply and range. Check that every
// returned checkpoint spends the minimum possible whole gross amount.
for (const fee of [500000n,4999999n,5000000n,10000000n,10000001n,890000000n])
  for (const [supply,decimals] of [[1_000_000n,0],[S,6],[100_000_000_000_000_000n,9]])
    for (const [fdv,quoteDecimals] of [[5000n,0],[5_000_000_000n,6],[10_000_000_000n,9]])
      for (const preset of CURVE_PRESETS) {
        const params={supply,decimals,fdv,quoteDecimals,cliff:fee,preset:preset.id};
        const c=launchCurve(params);
        checkCurve(c);
        for (const {paid,targetBps} of c.samples.slice(1)) {
          const fit=targetCurve({...params,paid,soldBps:targetBps});
          assert.equal(fit.target.soldBps,targetBps);
          assert.equal(fit.target.paid,paid);
          assert.deepEqual(fit.target,previewBuy(fit,paid));
          checkTrade(fit,paid);
        }
      }
console.log("V2 launch curve terms, fees, integer trade limits, target fit and recorded opening states passed");
