// lSOL, as a client sees it: the SPL stake pool behind it (program SPoo1…, the one every SPL stake pool
// shares), its exchange rate, and the two instructions the page uses: DepositSol (SOL in, lSOL out at the
// pool's rate, no liquidity needed) and WithdrawSol (lSOL in, SOL out of the pool's reserve). Layouts
// follow spl-stake-pool's `StakePool` account and `StakePoolInstruction` enum.

import { PublicKey, SystemProgram, SYSVAR_CLOCK_PUBKEY, SYSVAR_STAKE_HISTORY_PUBKEY, TransactionInstruction } from "@solana/web3.js";
import { Buffer } from "buffer";

export const STAKE_POOL_PROGRAM = new PublicKey("SPoo1Ku8WFXoNDMHPsrGSTSG1Y47rzgn41SLUNakuHy");
export const STAKE_PROGRAM = new PublicKey("Stake11111111111111111111111111111111111111");
const DEPOSIT_SOL = 14, WITHDRAW_SOL = 16, WITHDRAW_STAKE = 10;
export const STAKE_ACCOUNT_SIZE = 200;
/** The network's minimum delegation: a stake account split off an active one must hold at least this. */
export const MIN_DELEGATION = 1_000_000_000n;

const key = (b, o) => new PublicKey(b.subarray(o, o + 32));
const u64 = (b, o) => b.readBigUInt64LE(o);

/** Reads a stake pool account (the fixed part, then the fees the page needs, walking the optional fields). */
export function parseStakePool(address, data, program = STAKE_POOL_PROGRAM) {
  const b = Buffer.from(data);
  if (b[0] !== 1) return null; // account type: StakePool
  let o = 330 + 16; // after epoch_fee
  const fee = () => { const f = { denominator: u64(b, o), numerator: u64(b, o + 8) }; o += 16; return f; };
  const future = () => { const tag = b[o++]; if (tag) o += 16; };
  const option = () => { const some = b[o++]; const k = some ? key(b, o) : null; if (some) o += 32; return k; };
  future(); // next_epoch_fee
  option(); option(); // preferred deposit / withdraw validators
  fee(); const stakeWithdrawalFee = fee(); future(); o += 1; // stake deposit fee, stake withdrawal fee, next, referral
  const solDepositAuthority = option();
  const solDepositFee = fee();
  o += 1; // sol referral fee
  const solWithdrawAuthority = option();
  const solWithdrawalFee = fee();
  return {
    address, program,
    manager: key(b, 1), staker: key(b, 33), depositAuthority: key(b, 65), withdrawBump: b[97],
    validatorList: key(b, 98), reserve: key(b, 130), mint: key(b, 162), managerFee: key(b, 194), tokenProgram: key(b, 226),
    totalLamports: u64(b, 258), supply: u64(b, 266), lastUpdateEpoch: u64(b, 274),
    epochFee: { denominator: u64(b, 330), numerator: u64(b, 338) },
    solDepositAuthority, solDepositFee, solWithdrawAuthority, solWithdrawalFee, stakeWithdrawalFee,
    withdrawAuthority: PublicKey.findProgramAddressSync([address.toBuffer(), Buffer.from("withdraw")], program)[0],
  };
}

const cut = (amount, f) => (f.denominator === 0n ? 0n : (amount * f.numerator + f.denominator - 1n) / f.denominator);

/** lSOL minted for `lamports` deposited (the program's arithmetic: pool tokens at the pool's rate, less the deposit fee). */
export function depositQuote(pool, lamports) {
  const tokens = pool.supply === 0n || pool.totalLamports === 0n ? lamports : (lamports * pool.supply) / pool.totalLamports;
  return tokens - cut(tokens, pool.solDepositFee);
}

/** Lamports paid out for `tokens` of lSOL (less the withdrawal fee, then at the pool's rate). */
export function withdrawQuote(pool, tokens) {
  const after = tokens - cut(tokens, pool.solWithdrawalFee);
  return pool.supply === 0n ? 0n : (after * pool.totalLamports) / pool.supply;
}

/** Lamports of stake split off for `tokens` of lSOL by WithdrawStake (the stake withdrawal fee, then the rate). */
export function stakeWithdrawQuote(pool, tokens) {
  const after = tokens - cut(tokens, pool.stakeWithdrawalFee);
  return pool.supply === 0n ? 0n : (after * pool.totalLamports) / pool.supply;
}

/** SOL per lSOL, as a number. */
export const rate = (pool) => (pool.supply === 0n ? 1 : Number(pool.totalLamports) / Number(pool.supply));

const le64 = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v)); return b; };
const meta = (pubkey, isWritable, isSigner = false) => ({ pubkey, isWritable, isSigner });

/** DepositSol: `lamports` from `user` into the pool, lSOL to `destination` (the user's lSOL account). */
export function depositSolIx(pool, user, destination, lamports) {
  return new TransactionInstruction({
    programId: pool.program, data: Buffer.concat([Buffer.from([DEPOSIT_SOL]), le64(lamports)]),
    keys: [meta(pool.address, true), meta(pool.withdrawAuthority, false), meta(pool.reserve, true), meta(user, true, true),
      meta(destination, true), meta(pool.managerFee, true), meta(destination, true), meta(pool.mint, true),
      meta(SystemProgram.programId, false), meta(pool.tokenProgram, false)],
  });
}

/** WithdrawSol: `tokens` of lSOL from `source` (owned by `user`), SOL from the reserve to `user`. */
export function withdrawSolIx(pool, user, source, tokens) {
  return new TransactionInstruction({
    programId: pool.program, data: Buffer.concat([Buffer.from([WITHDRAW_SOL]), le64(tokens)]),
    keys: [meta(pool.address, true), meta(pool.withdrawAuthority, false), meta(user, false, true), meta(source, true),
      meta(pool.reserve, true), meta(user, true), meta(pool.managerFee, true), meta(pool.mint, true),
      meta(SYSVAR_CLOCK_PUBKEY, false), meta(SYSVAR_STAKE_HISTORY_PUBKEY, false), meta(STAKE_PROGRAM, false), meta(pool.tokenProgram, false)],
  });
}

/** The pool's stake account with a validator (seed suffix 0, the one the crank uses). */
export const validatorStake = (pool, vote) => PublicKey.findProgramAddressSync([vote.toBuffer(), pool.address.toBuffer()], pool.program)[0];

/** WithdrawStake: burn `tokens` of lSOL from `source`, and split that much of `from` (the validator's stake)
 * into `dest`, an uninitialized stake account, whose staker and withdrawer become `user`. */
export function withdrawStakeIx(pool, user, source, from, dest, tokens) {
  return new TransactionInstruction({
    programId: pool.program, data: Buffer.concat([Buffer.from([WITHDRAW_STAKE]), le64(tokens)]),
    keys: [meta(pool.address, true), meta(pool.validatorList, true), meta(pool.withdrawAuthority, false), meta(from, true),
      meta(dest, true), meta(user, false), meta(user, false, true), meta(source, true), meta(pool.managerFee, true), meta(pool.mint, true),
      meta(SYSVAR_CLOCK_PUBKEY, false), meta(pool.tokenProgram, false), meta(STAKE_PROGRAM, false)],
  });
}

// ------------------------------------------------------------------ unstaking at full value
//
// When the reserve can't pay at once, lSOL still turns into SOL at the pool's rate: WithdrawStake splits the
// lSOL's share of the validator's stake into a stake account of the user's own, which is deactivated in the
// same transaction. At the end of the epoch it is plain SOL in that account, and `claimTx` moves it to the
// wallet. Wallets show the stake account too, and can withdraw it themselves.

/** One transaction: a fresh stake account (rent from the user), WithdrawStake into it, deactivate it. */
export function delayedUnstakeTx(pool, user, vote, tokens, rent, priority = 0) {
  const dest = Keypair.generate();
  const tx = new Transaction().add(...budget(120_000, priority),
    SystemProgram.createAccount({ fromPubkey: user, newAccountPubkey: dest.publicKey, lamports: rent, space: STAKE_ACCOUNT_SIZE, programId: STAKE_PROGRAM }),
    withdrawStakeIx(pool, user, lsolAccount(pool, user), validatorStake(pool, vote), dest.publicKey, tokens),
    ...StakeProgram.deactivate({ stakePubkey: dest.publicKey, authorizedPubkey: user }).instructions);
  return { tx, signers: [dest], stake: dest.publicKey };
}

/** A stake account read from its bytes: who may withdraw it, its delegation, and its lamports. */
export function parseStakeAccount(pubkey, lamports, data) {
  const b = Buffer.from(data);
  if (b.length < STAKE_ACCOUNT_SIZE) return null;
  const state = b.readUInt32LE(0); // 1 initialized, 2 delegated
  if (state !== 1 && state !== 2) return null;
  const s = { pubkey, lamports: BigInt(lamports), state, withdrawer: key(b, 44), rent: u64(b, 4) };
  if (state === 2) Object.assign(s, { voter: key(b, 124), stake: u64(b, 156), activationEpoch: u64(b, 164), deactivationEpoch: u64(b, 172) });
  return s;
}

/** Where an unstake stands at `epoch`: still staked, cooling down until the epoch ends, or ready to claim. */
export function unstakeStatus(s, epoch) {
  if (s.state === 1) return "ready";
  if (s.deactivationEpoch === 0xffffffffffffffffn) return "active";
  return BigInt(epoch) > s.deactivationEpoch ? "ready" : "cooling";
}

/** Every lamport of a stake account that has cooled down, to the wallet (the account closes). */
export function claimTx(user, stake, lamports, priority = 0) {
  const tx = new Transaction().add(...budget(10_000, priority),
    ...StakeProgram.withdraw({ stakePubkey: stake, authorizedPubkey: user, toPubkey: user, lamports: Number(lamports) }).instructions);
  return { tx, signers: [] };
}

// ------------------------------------------------------------------ swaps through lSOL
//
// A launch pool trades a token against lSOL. Someone paying SOL never holds lSOL for longer than one
// transaction: their SOL is deposited into the stake pool (lSOL at the pool's rate, no slippage) and that
// lSOL is swapped on the AMM; selling, the token is swapped for lSOL and the lSOL withdrawn as SOL from
// the reserve. A sliver of lSOL (a rounding margin) may stay in the wallet, earning the staking yield.

import { ComputeBudgetProgram, Keypair, StakeProgram, Transaction } from "@solana/web3.js";
import * as amm from "./amm.js";

export const MARGIN = 1000n; // the swap spends lSOL minted less 0.1%: the rate can move at an epoch's turn

function budget(units, microLamports) {
  const ixs = [ComputeBudgetProgram.setComputeUnitLimit({ units })];
  if (microLamports > 0) ixs.push(ComputeBudgetProgram.setComputeUnitPrice({ microLamports }));
  return ixs;
}
const lsolAccount = (pool, user) => amm.ataOf(user, pool.mint, pool.tokenProgram);

/** SOL straight into lSOL. */
export function stakeTx(pool, user, lamports, priority = 0) {
  const dest = lsolAccount(pool, user);
  const tx = new Transaction().add(...budget(60_000, priority), amm.createAtaIx(user, user, pool.mint, pool.tokenProgram), depositSolIx(pool, user, dest, lamports));
  return { tx, signers: [] };
}

/** lSOL straight back to SOL, from the reserve. */
export function unstakeTx(pool, user, tokens, priority = 0) {
  const tx = new Transaction().add(...budget(80_000, priority), withdrawSolIx(pool, user, lsolAccount(pool, user), tokens));
  return { tx, signers: [] };
}

/** What a SOL → token swap through lSOL pays: the lSOL minted, the part swapped, and the token out. */
export function buyQuote(pool, ammPool, lamports) {
  const minted = depositQuote(pool, lamports);
  const spend = minted - minted / MARGIN;
  const aToB = ammPool.mintA.equals(pool.mint);
  return { minted, spend, aToB, out: amm.poolSwapOut(ammPool, aToB, spend) };
}

/** What a token → SOL swap through lSOL pays: the lSOL out of the AMM, and the SOL it withdraws. */
export function sellQuote(pool, ammPool, amountIn) {
  const aToB = !ammPool.mintA.equals(pool.mint);
  const lsol = amm.poolSwapOut(ammPool, aToB, amountIn);
  return { lsol, aToB, out: withdrawQuote(pool, lsol) };
}

/** SOL → token: deposit, then swap the lSOL minted (less the margin) for at least `minOut` of the token. */
export function buyTx(program, pool, ammPool, user, lamports, minOut, priority = 0) {
  const q = buyQuote(pool, ammPool, lamports);
  const accs = amm.userAccounts(ammPool, user);
  const outMint = q.aToB ? ammPool.mintB : ammPool.mintA, outProg = q.aToB ? ammPool.progB : ammPool.progA;
  const tx = new Transaction().add(...budget(140_000, priority),
    amm.createAtaIx(user, user, pool.mint, pool.tokenProgram), depositSolIx(pool, user, lsolAccount(pool, user), lamports),
    amm.createAtaIx(user, user, outMint, outProg), amm.swapIx(program, ammPool, user, accs, q.aToB, q.spend, minOut));
  return { tx, signers: [] };
}

/** token → SOL: swap for at least `minLsol` of lSOL, then withdraw exactly that as SOL. */
export function sellTx(program, pool, ammPool, user, amountIn, minLsol, priority = 0) {
  const accs = amm.userAccounts(ammPool, user);
  const aToB = !ammPool.mintA.equals(pool.mint);
  const tx = new Transaction().add(...budget(160_000, priority),
    amm.createAtaIx(user, user, pool.mint, pool.tokenProgram),
    amm.swapIx(program, ammPool, user, accs, aToB, amountIn, minLsol),
    withdrawSolIx(pool, user, lsolAccount(pool, user), minLsol));
  return { tx, signers: [] };
}
