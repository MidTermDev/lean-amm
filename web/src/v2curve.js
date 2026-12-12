// One-sided v2 launches on ordinary SPL token pairs. All amounts and rates
// are integers. No transfer taxes, hooks, changing fees or LP movements are
// modeled here. Each receipt starts from the same newly opened pool.
import { DEN, U64, previewOpen, protocolRate, quote } from "./v2.js";

export const CURVE_PRESETS = Object.freeze([
  {id:"classic",label:"Classic",description:"The price climbs fastest. The formula has no upper price limit."},
  {id:"balanced",label:"Balanced",description:"A gentler rise toward four times the opening price."},
  {id:"gentle",label:"Gentle",description:"The flattest preset. The price approaches 1.5625 times its start."},
].map(Object.freeze));

const BPS=10_000n, ceil=(n,d)=>(n+d-1n)/d, min=(a,b)=>a<b?a:b;
const check=(ok,message)=>{ if (!ok) throw Error(message); };
const units=x=>typeof x==="bigint" && x>=0n && x<=U64;
const scale=d=>10n**BigInt(d);
const validDecimals=d=>Number.isInteger(d) && d>=0 && d<=255;
const gross=(net,cliff)=>ceil(net*DEN,DEN-cliff);
const milestones=[0,1000,2500,5000,7500,9000];

function inputs({fdv,quoteDecimals,cliff,supply=1_000_000_000_000_000n,decimals=6}) {
  check(units(fdv) && fdv>0n,"Enter a positive starting FDV in the quote token.");
  check(validDecimals(quoteDecimals) && validDecimals(decimals),"Check the token decimals.");
  check(units(supply) && supply>1n,"Supply must contain at least two base units and fit in 64 bits.");
  check(units(cliff) && cliff>=500_000n && cliff<=890_000_000n,"Choose a swap fee from 0.05% to 89%.");
  return {fdv,quoteDecimals,cliff,supply,decimals};
}

// Plain display strings, retaining precision for sub-atomic per-token
// prices. Only the final display is rounded. No quote uses this result.
function decimal(n,d) {
  const places=Math.max(0,12+String(d).length-String(n).length);
  const base=scale(places), scaled=(n*base+d/2n)/d;
  const fraction=String(scaled%base).padStart(places,"0").replace(/0+$/,"");
  return String(scaled/base)+(fraction?"."+fraction:"");
}

// n/d is the marginal reserve price in raw quote units per raw token.
// fdv is truncated to a whole quote base unit and excludes swap fees.
function marginal(c,n,d) {
  return {
    fdv:n*c.supply/d,
    price:decimal(n*scale(c.decimals),d*scale(c.quoteDecimals)),
    multiple:decimal(n*(c.supply+c.virtualA),d*c.virtualB),
  };
}

function receipt(c,paid) {
  const {supply,virtualA,virtualB}=c;
  let sold=0n,fee=0n,protocolFee=0n,lpFee=0n;
  if (paid) {
    const side=(reserve,virtual)=>({reserve,virtual,owed:0n,protocol:0n});
    const pool={...c.terms,liquidity:c.liquidity,compound:0,activation:0n,
      a:side(supply,virtualA),b:side(0n,virtualB)};
    const q=quote(pool,false,paid,{unixTime:0n});
    if (!q) return null;
    sold=q.received; fee=q.total; lpFee=q.lp; protocolFee=q.protocol;
  }
  const net=paid-fee,remaining=supply-sold;
  return {
    soldBps:Number(sold*BPS/supply),sold,paid,net,fee,lpFee,protocolFee,remaining,
    ...marginal(c,virtualB+net,remaining+virtualA),
  };
}

/** One hypothetical opening buy. paid is gross quote input in base units.
 * net is the increase in real quote reserves. Fees stay in separate books.
 * An unavailable size produces null, including any complete sell-out.
 */
export function previewBuy(curve,paid) {
  if (!curve || !units(paid) || !paid || paid<curve.minPaid || paid>curve.maxPaid) return null;
  return receipt(curve,paid);
}

/** Least gross spend to buy at least the requested share at the opening
 * fee. The RPC and program use whole base units, so the result may overshoot. */
export function previewShare(curve,bps) {
  if (!curve || !Number.isInteger(bps) || bps<0 || bps>=10000) return null;
  if (!bps) return curve.samples[0];
  const sold=ceil(curve.supply*BigInt(bps),BPS);
  if (sold>=curve.supply) return null;
  const net=ceil(sold*curve.virtualB,curve.supply+curve.virtualA-sold);
  return previewBuy(curve,gross(net,curve.cliff));
}

/** Derive launch terms from a starting FDV in quote base units, a static
 * fee in parts per billion and optional raw virtual base supply. All real
 * tokens go to A. B starts empty. Virtual reserves are pricing inputs.
 */
export function launchCurve(options={}) {
  const base=inputs(options),{fdv,cliff,supply}=base;
  const preset=options.virtualA!==undefined?"custom":(options.preset??"classic");
  const virtualA=preset==="custom"?options.virtualA:
    preset==="classic"?0n:preset==="balanced"?supply:preset==="gentle"?4n*supply:null;
  check(units(virtualA),"Choose a curve or enter a nonnegative virtual token amount.");
  const a=supply+virtualA;
  check(a<=U64,"Reduce the supply or the virtual token amount.");
  // Starting FDV = supply * B / A. Rounding B up adds strictly less than
  // one quote base unit to that FDV because A >= supply.
  const b=ceil(fdv*a,supply);
  check(b<U64,"Reduce the starting FDV or choose a steeper curve to leave room for buys.");
  const terms={sendA:supply,sendB:0n,virtualA,virtualB:b,cliff,byTime:true,adjustable:false,mode:1};
  const {liquidity}=previewOpen({clock:{unixTime:0n},infoA:{},infoB:{}},terms);

  // The exact output is floor(A*n/(B+n)) for n = floor(paid*(DEN-fee)/DEN).
  // Require 1 <= output < supply and B+n <= UInt64.max, even if virtual A
  // gives a finite theoretical price at 100% sold.
  const minPaid=gross(ceil(b,a-1n),cliff);
  const capacity=U64-b;
  const maxNet=virtualA?min(capacity,(supply*b-1n)/virtualA):capacity;
  const maxPaid=min(U64,gross(maxNet+1n,cliff)-1n);
  check(maxPaid>=minPaid,"No opening trade fits. Check the FDV, token units and virtual amounts.");
  const c={...base,preset,terms,virtualA,virtualB:b,liquidity,minPaid,maxPaid,protocolRate:protocolRate(cliff)};
  const start=receipt(c,0n),first=previewBuy(c,minPaid),last=previewBuy(c,maxPaid);
  check(first && last,"Check the opening trade limits.");
  // At full depletion the continuous reserve price tends to A*B/vA².
  // The crossing is never a valid quote. Its gross spend may exceed u64.
  let ceiling=null;
  if (virtualA) {
    const net=ceil(supply*b,virtualA);
    ceiling={...marginal(c,a*b,virtualA*virtualA),paid:gross(net,cliff),net};
  }
  const samples=[{targetBps:0,...start}];
  for (const targetBps of milestones.slice(1)) {
    const target=ceil(supply*BigInt(targetBps),BPS);
    if (target>=supply) continue;
    const paid=gross(ceil(target*b,a-target),cliff);
    const sample=previewBuy(c,paid);
    if (sample) samples.push({targetBps,...sample});
  }
  const warnings=[];
  if (fdv*a!==b*supply) warnings.push("The opening FDV rounds up by less than one quote base unit.");
  if (samples.some(s=>s.soldBps!==s.targetBps))
    warnings.push("Whole base units can make a buy exceed the selected share.");
  if (samples.length!==milestones.length || (ceiling && maxPaid+1n<ceiling.paid))
    warnings.push("Token or reserve limits restrict large buys on this curve.");
  return {...c,actualFdv:start.fdv,startPrice:start.price,ceiling,samples,
    minSold:first.sold,remaining:last.remaining,warning:warnings.join(" ")};
}

/** Fit the virtual base reserve to one gross spend and a desired sold
 * share in integer basis points. Round the target up to a whole token base
 * unit. At the Classic boundary a whole quote unit can overfill the last
 * fraction of a basis point. Always display the returned target receipt.
 */
export function targetCurve(options={}) {
  const base=inputs(options), {supply,fdv,cliff}=base;
  const {paid,soldBps}=options;
  check(Number.isInteger(soldBps) && soldBps>0 && soldBps<10000,"Choose a share from 0.01% to 99.99%.");
  check(units(paid) && paid>0n,"Enter a positive gross quote amount.");
  const x=ceil(supply*BigInt(soldBps),BPS), n=paid*(DEN-cliff)/DEN;
  check(x<supply,"Leave at least one token base unit in the pool.");
  check(n+fdv<=U64,"Lower the FDV or the spend to fit the quote reserve.");
  const gap=n*supply-fdv*x;
  check(gap>0n,"Increase the spend or reduce the starting FDV to sell that share.");
  const sold=a=>a*n/(ceil(fdv*a,supply)+n);
  const classic=sold(supply);
  // Accept the Classic checkpoint itself when its least whole net spend
  // crosses x by a fraction of a basis point. Its exact receipt is shown.
  const rounded=classic>x && n===ceil(x*fdv,supply-x) && classic*BPS/supply===BigInt(soldBps);
  check(classic<=x || rounded,"That spend buys more than the target on Classic. Reduce it or raise the starting FDV.");
  let a=supply;
  if (classic<x) {
    // ceil(fdv*A/supply) < fdv*A/supply + 1 yields a sufficient upper
    // bracket. Respect both effective-reserve bounds. Integer rounding can
    // make sold(A) fall, but a unit step up in A raises it by at most one
    // unit. Therefore adjacent failing/passing values hit x exactly.
    let lo=supply;
    const maxA=min(U64,(U64-n)*supply/fdv);
    a=min(maxA,ceil(x*supply*(n+1n),gap));
    check(sold(a)>=x,"That target needs more reserve capacity. Increase spend or lower the starting FDV.");
    while (lo+1n<a) {
      const mid=(lo+a)/2n;
      if (sold(mid)>=x) a=mid;
      else lo=mid;
    }
  }
  const curve=launchCurve({...base,virtualA:a-supply});
  const target=previewBuy(curve,paid);
  check(target?.sold===(rounded?classic:x),"Choose a different spend or share for these token units.");
  const warning=rounded?"The smallest net spend for this share buys slightly more than the target.":
    target.soldBps!==soldBps?"The target rounds up to the next whole token base unit.":"";
  return {...curve,target,warning:[curve.warning,warning].filter(Boolean).join(" ")};
}
