// lSOL's upkeep, run every few minutes (a systemd timer on the validator's box):
//   node scripts/lsol-crank.mjs --pool <POOL> --vote <VOTE ACCOUNT> --staker <KEYPAIR> [--fee-payer <KEYPAIR>] [--url <RPC>] [--cli <spl-stake-pool>]
//
// 1. update: once an epoch, the pool's balances take in the rewards (anyone may do this; the rate of lSOL
//    to SOL rises with it).
// 2. Deposits wait in the reserve, as SOL, until there is enough to stake (the network's minimum
//    delegation, 1 SOL, plus a stake account's rent): then the validator is added to the pool.
// 3. Of what the pool holds, about BUFFER stays in the reserve, so that lSOL can be withdrawn as SOL at
//    once; the rest is delegated to the validator. If withdrawals drain the reserve below half of that,
//    stake is deactivated to refill it (it arrives at the next epoch).
// The staker key can only move stake between the reserve and the pool's validators: it cannot take
// anything out of the pool.
import { execFileSync } from "node:child_process";

const args = Object.fromEntries(process.argv.slice(2).reduce((a, x, i, all) => (x.startsWith("--") ? [...a, [x.slice(2), all[i + 1]]] : a), []));
const CLI = args.cli || "spl-stake-pool";
const base = ["--url", args.url || "https://api.mainnet-beta.solana.com", "--keypair", args.staker, "--staker", args.staker, ...(args["fee-payer"] ? ["--fee-payer", args["fee-payer"]] : [])];
const BUFFER = Number(args.buffer || 0.25);
const MIN_DELEGATION = 1_000_000_000n, STAKE_RENT = 2_282_880n;
const forList = (x, i, all) => !["--staker", "--fee-payer"].includes(x) && !["--staker", "--fee-payer"].includes(all[i - 1]);
const run = (...a) => execFileSync(CLI, [...(a[0] === "list" ? base.filter(forList) : base), ...a], { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });
const sol = (l) => (Number(l) / 1e9).toFixed(4);

function state() {
  const d = JSON.parse(run("list", args.pool, "--output", "json"));
  const validators = d.validatorList || [];
  const staked = validators.reduce((s, v) => s + BigInt(v.activeStakeLamports) + BigInt(v.transientStakeLamports), 0n);
  const total = BigInt(d.totalLamports);
  return { total, reserve: total - staked, validator: validators.find((v) => v.voteAccountAddress === args.vote), transient: validators.some((v) => BigInt(v.transientStakeLamports) > 0n) };
}

try { run("update", args.pool); } catch (e) { console.log("update:", (e.stderr || e.message).trim().split("\n").pop()); }
let s = state();
console.log(`pool ${args.pool}: ${sol(s.total)} SOL, reserve ${sol(s.reserve)}${s.validator ? `, staked with ${args.vote}: ${sol(BigInt(s.validator.activeStakeLamports))} active, ${sol(BigInt(s.validator.transientStakeLamports))} moving` : ", validator not added yet"}`);
const buffer = BigInt(Math.floor(Number(s.total) * BUFFER));

if (!s.validator) {
  if (s.reserve >= MIN_DELEGATION + STAKE_RENT * 2n) {
    console.log(run("add-validator", args.pool, args.vote).trim().split("\n").pop());
  } else console.log(`waiting for deposits: ${sol(MIN_DELEGATION + STAKE_RENT * 2n - s.reserve)} SOL more before the validator can be added`);
} else if (s.transient) {
  console.log("stake is moving this epoch: nothing more to do until it settles");
} else if (s.reserve > buffer + MIN_DELEGATION + STAKE_RENT) {
  const amount = s.reserve - buffer - STAKE_RENT;
  console.log(`delegating ${sol(amount)} SOL`, run("increase-validator-stake", args.pool, args.vote, sol(amount)).trim().split("\n").pop());
} else if (s.reserve < buffer / 2n && BigInt(s.validator.activeStakeLamports) > MIN_DELEGATION + buffer) {
  const amount = buffer - s.reserve;
  if (amount >= MIN_DELEGATION) console.log(`refilling the reserve with ${sol(amount)} SOL`, run("decrease-validator-stake", args.pool, args.vote, sol(amount)).trim().split("\n").pop());
} else console.log("balanced");
