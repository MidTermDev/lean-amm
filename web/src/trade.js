import { Buffer } from "buffer";
import { PublicKey } from "@solana/web3.js";
import * as amm from "./amm.js";
import * as sp from "./stakepool.js";

const U64_MAX = (1n << 64n) - 1n;
export function parseUnits(text, decimals) {
  const t = String(text).trim();
  if (!Number.isInteger(decimals) || decimals < 0 || decimals > 255 ||
      t.length > 280 || !/^(?:\d+\.?\d*|\.\d+)$/.test(t)) return null;
  const [w, f = ""] = t.split(".");
  if (f.length > decimals && /[1-9]/.test(f.slice(decimals))) return null;
  const units = BigInt((w || "0") + f.slice(0, decimals).padEnd(decimals, "0"));
  return units <= U64_MAX ? units : null;
}

// Use exact amounts in editable fields and in the final review, including amounts above 1,000.
export function plain(units, decimals) {
  const n = units < 0n ? -units : units;
  const base = 10n ** BigInt(decimals);
  const frac = (n % base).toString().padStart(decimals, "0").replace(/0+$/, "");
  return (units < 0n ? "-" : "") + String(n / base) + (frac ? "." + frac : "");
}

export function viaPools(first, second, slip) {
  const mid = amm.atLeast(first.out, slip);
  const p = first.p, p2 = second.p, aToB = first.aToB, aToB2 = second.aToB;
  const via = (aToB ? p.mintB : p.mintA);
  if (!via.equals(aToB2 ? p2.mintA : p2.mintB) ||
      !(aToB ? p.progB : p.progA).equals(aToB2 ? p2.progA : p2.progB)) return null;
  return {
    kind: "hop", via: via.toBase58(), p, p2, aToB, aToB2, mid, midOut: first.out,
    decMid: aToB ? p.decB : p.decA, out: amm.poolSwapOut(p2, aToB2, mid),
    decIn: aToB ? p.decA : p.decB, decOut: aToB2 ? p2.decB : p2.decA,
    progIn: aToB ? p.progA : p.progB, progOut: aToB2 ? p2.progB : p2.progA
  };
}

// Marginal price, in display units, for the very same route. This avoids rounding a
// small sample trade to zero on low-priced tokens. Only the display uses floating point.
export function routeRate(b, slip, stake) {
  const feeFactor = f => f.denominator ? 1 - Number(f.numerator) / Number(f.denominator) : 1;
  const poolRate = (p, aToB) => {
    const a = Number(p.resA + (p.virtA ?? 0n)), y = Number(p.resB + (p.virtB ?? 0n));
    return (aToB ? y / a : a / y) * (1 - p.fee / 10000);
  };
  let value;
  if (b.kind === "amm") value = poolRate(b.p,b.aToB);
  if (b.kind === "hop") value = poolRate(b.p,b.aToB) * (1 - slip / 10000) * poolRate(b.p2,b.aToB2);
  if (b.kind === "stake" || b.kind === "buy") {
    value = feeFactor(stake.solDepositFee) / sp.rate(stake);
    if (b.kind === "buy") value *= (1 - 1 / Number(sp.MARGIN)) * poolRate(b.p,b.p.mintA.equals(stake.mint));
  }
  if (b.kind === "unstake" || b.kind === "sell") {
    value = feeFactor(stake.solWithdrawalFee) * sp.rate(stake);
    if (b.kind === "sell") value *= poolRate(b.p,!b.p.mintA.equals(stake.mint)) * (1 - slip / 10000);
  }
  value *= 10 ** (b.decIn - b.decOut);
  return Number.isFinite(value) && value > 0 ? value : null;
}

export function routeOutput(b, amount, slip, stake) {
  if (b.kind === "amm") return amm.poolSwapOut(b.p, b.aToB, amount);
  if (b.kind === "hop") {
    const mid = amm.atLeast(amm.poolSwapOut(b.p, b.aToB, amount), slip);
    return amm.poolSwapOut(b.p2, b.aToB2, mid);
  }
  if (b.kind === "stake") return sp.depositQuote(stake, amount);
  if (b.kind === "unstake") return sp.withdrawQuote(stake, amount);
  if (b.kind === "buy") return sp.buyQuote(stake, b.p, amount).out;
  if (b.kind === "sell") return sp.withdrawQuote(stake, amm.atLeast(sp.sellQuote(stake, b.p, amount).lsol, slip));
  throw new Error("Unknown trading route.");
}

function requireQuote(condition) {
  if (!condition) throw new Error("The pool or rate changed. Review a new quote before signing.");
}
const eq = (a, b, fields) => fields.every(f => a[f].equals(b[f]));

function checkedPool(program, previous, [account, mintA, mintB, va, vb]) {
  requireQuote(account?.owner.equals(program) && !account.executable);
  const p = amm.parsePool(previous.address, account.data);
  requireQuote(p && p.fee === previous.fee && p.fee <= 1000 &&
    p.decA === previous.decA && p.decB === previous.decB &&
    eq(p, previous, ["mintA", "mintB", "auth", "vaultA", "vaultB", "lpMint"]) &&
    p.virtA === (previous.virtA ?? 0n) && p.virtB === (previous.virtB ?? 0n));
  const derived = PublicKey.createProgramAddressSync([Buffer.from("auth"), p.address.toBuffer(), Buffer.from([p.bump])], program);
  requireQuote(derived.equals(p.auth) && !p.mintA.equals(p.mintB));
  for (const [side, m, v] of [["A",mintA,va],["B",mintB,vb]]) {
    const token = previous["prog" + side];
    requireQuote((token.equals(amm.TOKEN) || token.equals(amm.TOKEN_2022)) &&
      m?.owner.equals(token) && !m.executable && m.data.length >= 82 && m.data[45] === 1 &&
      m.data[44] === p["dec" + side] && v?.owner.equals(token) && !v.executable &&
      v.data.length >= 165 && v.data[108] === 1 &&
      new PublicKey(v.data.subarray(0,32)).equals(p["mint" + side]) &&
      new PublicKey(v.data.subarray(32,64)).equals(p.auth) &&
      v.data.readBigUInt64LE(64) >= p["res" + side]);
    p["prog" + side] = token;
  }
  return p;
}

const poolKeys = p => [p.address, p.mintA, p.mintB, p.vaultA, p.vaultB];
export async function freshPool(connection, program, previous) {
  return checkedPool(program, previous, await connection.getMultipleAccountsInfo(poolKeys(previous), "confirmed"));
}

// Re-read all legs in one confirmed snapshot. Only a transaction with the reviewed
// addresses, exact spends and minima may go to the wallet, even if another route is better now.
export async function refreshTrade(connection, program, q, stake) {
  const b = q.best, usesStake = ["stake","unstake","buy","sell"].includes(b.kind);
  requireQuote(q.min > 0n && q.amount > 0n && (!usesStake || stake));
  const keys = [b.p,b.p2].filter(Boolean).flatMap(poolKeys);
  if (usesStake) keys.push(stake.address, stake.reserve);
  const snapshot = await connection.getMultipleAccountsInfo(keys, "confirmed");
  const p = b.p && checkedPool(program, b.p, snapshot.slice(0,5));
  const p2 = b.p2 && checkedPool(program, b.p2, snapshot.slice(5,10));
  let current = null;
  if (usesStake) {
    const [account, reserve] = snapshot.slice(-2);
    requireQuote(account?.owner.equals(sp.STAKE_POOL_PROGRAM) && reserve?.owner.equals(sp.STAKE_PROGRAM));
    current = sp.parseStakePool(stake.address, account.data);
    requireQuote(current && eq(current, stake, ["mint","reserve","managerFee","tokenProgram"]));
    if (b.kind === "sell" || b.kind === "unstake") requireQuote(q.min + 2_282_880n <= BigInt(reserve.lamports));
  }
  switch (b.kind) {
    case "amm":
      requireQuote(amm.poolSwapOut(p, b.aToB, q.amount) >= q.min);
      break;
    case "hop":
      requireQuote(b.mid > 0n && amm.poolSwapOut(p, b.aToB, q.amount) >= b.mid);
      requireQuote(amm.poolSwapOut(p2, b.aToB2, b.mid) >= q.min);
      break;
    case "buy": {
      const fresh = sp.buyQuote(current, p, q.amount);
      requireQuote(fresh.spend === b.q.spend && fresh.out >= q.min);
      break;
    }
    case "sell":
      requireQuote(b.minL > 0n && sp.sellQuote(current, p, q.amount).lsol >= b.minL);
      requireQuote(sp.withdrawQuote(current, b.minL) >= q.min);
      break;
    case "stake":
    case "unstake":
      requireQuote(routeOutput(b, q.amount, 0, current) >= q.min);
      break;
    default: throw new Error("Unknown trading route.");
  }
  return current;
}
