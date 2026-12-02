// lSOL routing, end to end on a local validator running the SPL stake pool and build/lean_amm.so:
//   node test/lsol-e2e.mjs <RPC> <AMM PROGRAM> <STAKE POOL> <FUNDED KEYPAIR JSON>
// Stakes SOL into lSOL, opens a TOKEN/lSOL pool, buys TOKEN with SOL in one transaction (deposit + swap),
// sells it back for SOL (swap + withdraw), and checks each step against the quotes.
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { Buffer } from "buffer";
import { readFileSync } from "node:fs";
import * as amm from "../src/amm.js";
import * as sp from "../src/stakepool.js";

const [rpc, programId, poolId, keyFile] = process.argv.slice(2);
const connection = new Connection(rpc, "confirmed");
const program = new PublicKey(programId);
const user = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(keyFile))));
const sign = async (tx) => { tx.partialSign(user); return connection.sendRawTransaction(tx.serialize()); };
const send = (built) => amm.send(connection, user.publicKey, built, sign);
let failed = 0;
const check = (what, ok, detail = "") => { console.log(`${ok ? "ok  " : "FAIL"}  ${what}${detail ? ` (${detail})` : ""}`); if (!ok) failed++; };
const tokenBalance = async (a) => { const i = await connection.getAccountInfo(a); return i ? i.data.readBigUInt64LE(64) : 0n; };
const stakePool = async () => sp.parseStakePool(new PublicKey(poolId), (await connection.getAccountInfo(new PublicKey(poolId))).data);

async function mintToken(decimals, amount) {
  const m = Keypair.generate();
  const rent = await connection.getMinimumBalanceForRentExemption(82);
  const ata = amm.ataOf(user.publicKey, m.publicKey, amm.TOKEN);
  const le = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; };
  const tx = new Transaction().add(
    SystemProgram.createAccount({ fromPubkey: user.publicKey, newAccountPubkey: m.publicKey, lamports: rent, space: 82, programId: amm.TOKEN }),
    new TransactionInstruction({ programId: amm.TOKEN, keys: [{ pubkey: m.publicKey, isWritable: true, isSigner: false }], data: Buffer.concat([Buffer.from([20, decimals]), user.publicKey.toBuffer(), Buffer.from([0])]) }),
    amm.createAtaIx(user.publicKey, user.publicKey, m.publicKey, amm.TOKEN),
    new TransactionInstruction({ programId: amm.TOKEN, data: Buffer.concat([Buffer.from([7]), le(amount)]),
      keys: [{ pubkey: m.publicKey, isWritable: true, isSigner: false }, { pubkey: ata, isWritable: true, isSigner: false }, { pubkey: user.publicKey, isWritable: false, isSigner: true }] }));
  await send({ tx, signers: [m] });
  return m.publicKey;
}

let pool = await stakePool();
check("stake pool parsed", pool !== null, `rate ${sp.rate(pool).toFixed(9)} SOL per lSOL, withdrawal fee ${pool.solWithdrawalFee.numerator}/${pool.solWithdrawalFee.denominator}`);
const lsolAta = amm.ataOf(user.publicKey, pool.mint, pool.tokenProgram);

// 1. SOL → lSOL
const before = await tokenBalance(lsolAta);
const q1 = sp.depositQuote(pool, 3_000_000_000n);
await send(sp.stakeTx(pool, user.publicKey, 3_000_000_000n));
check("stake 3 SOL: lSOL as quoted", (await tokenBalance(lsolAta)) - before === q1, `${q1}`);

// 2. a launch: TOKEN / lSOL, 1,000,000 TOKEN against 1 lSOL
const token = await mintToken(6, 10_000_000_000_000n);
const opened = await amm.openPoolTx(connection, program, user.publicKey, token, pool.mint, 100);
await send(opened);
let ammPool = await amm.withPrograms(connection, opened.pool);
await send(amm.depositTx(program, ammPool, user.publicKey, 1_000_000_000_000n, 1_000_000_000n, 0n));
const reload = async () => {
  const p = amm.parsePool(ammPool.address, (await connection.getAccountInfo(ammPool.address)).data);
  ammPool = { ...p, progA: ammPool.progA, progB: ammPool.progB };
};
await reload();
check("TOKEN/lSOL pool opened and funded", ammPool.resA === 1_000_000_000_000n && ammPool.resB === 1_000_000_000n);

// 3. buy TOKEN with 0.1 SOL, one transaction
pool = await stakePool();
const tokAta = amm.ataOf(user.publicKey, token, amm.TOKEN);
const tok0 = await tokenBalance(tokAta), lsol0 = await tokenBalance(lsolAta);
const qb = sp.buyQuote(pool, ammPool, 100_000_000n);
await send(sp.buyTx(program, pool, ammPool, user.publicKey, 100_000_000n, amm.atLeast(qb.out, 50)));
const got = (await tokenBalance(tokAta)) - tok0;
check("buy with SOL: TOKEN as quoted", got === qb.out, `${got} TOKEN units for 0.1 SOL`);
check("buy with SOL: the margin's sliver of lSOL stays", (await tokenBalance(lsolAta)) - lsol0 === qb.minted - qb.spend, `${qb.minted - qb.spend}`);

// 4. sell that TOKEN back for SOL, one transaction
await reload(); pool = await stakePool();
const sol0 = BigInt(await connection.getBalance(user.publicKey));
const qs = sp.sellQuote(pool, ammPool, got);
const minLsol = amm.atLeast(qs.lsol, 50);
await send(sp.sellTx(program, pool, ammPool, user.publicKey, got, minLsol));
const solGot = BigInt(await connection.getBalance(user.publicKey)) - sol0;
// (from the manager's own fee account the program takes no withdrawal fee: the test wallet manages this pool)
const expect = lsolAta.equals(pool.managerFee) ? sp.withdrawQuote({ ...pool, solWithdrawalFee: { numerator: 0n, denominator: 0n } }, minLsol) : sp.withdrawQuote(pool, minLsol);
check("sell for SOL: SOL received (less the transaction fee)", solGot > expect - 20_000n && solGot <= expect, `${solGot} lamports, quote ${expect}`);

// 5. what lSOL is left goes back to SOL
pool = await stakePool();
const rest = await tokenBalance(lsolAta);
await send(sp.unstakeTx(pool, user.publicKey, rest - 1_000_000_000n));
check("unstake: lSOL burnt", (await tokenBalance(lsolAta)) === 1_000_000_000n);

console.log(failed ? `${failed} FAILED` : "all passed");
process.exit(failed ? 1 : 0);
