// A launch, end to end on a local validator running the SPL stake pool, Metaplex token metadata and
// build/lean_amm.so:   node test/launch-e2e.mjs <RPC> <AMM PROGRAM> <STAKE POOL> <FUNDED KEYPAIR JSON>
// A new token is made, named and opened on a curve against lSOL in one transaction; a buyer pays SOL for
// it (staked into lSOL and swapped, one transaction) and sells half back for SOL.
import { Connection, Keypair, LAMPORTS_PER_SOL, PublicKey } from "@solana/web3.js";
import { readFileSync } from "node:fs";
import * as amm from "../src/amm.js";
import * as sp from "../src/stakepool.js";

const [rpc, programId, poolId, keyFile] = process.argv.slice(2);
const connection = new Connection(rpc, "confirmed");
const program = new PublicKey(programId);
const creator = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(keyFile))));
const sender = (kp) => async (tx) => { tx.partialSign(kp); return connection.sendRawTransaction(tx.serialize()); };
let failed = 0;
const check = (what, ok, detail = "") => { console.log(`${ok ? "ok  " : "FAIL"}  ${what}${detail ? ` (${detail})` : ""}`); if (!ok) failed++; };
const tokenBalance = async (a) => { const i = await connection.getAccountInfo(a); return i ? i.data.readBigUInt64LE(64) : 0n; };
const stakePool = async () => sp.parseStakePool(new PublicKey(poolId), (await connection.getAccountInfo(new PublicKey(poolId))).data);

let pool = await stakePool();
const supply = 1_000_000_000_000_000n, virtB = 69_400_000_000n;
const built = await amm.launchTx(connection, program, creator.publicKey,
  { name: "Lean Test Coin", symbol: "LTC", uri: "https://ipfs.io/ipfs/bafkreihdwdcefgh4dqkjv67uzcmw7ojee6xedzdetojuzjevtenxquvyku", supply, decimals: 6, quote: pool.mint, virtB });
{
  const { blockhash } = await connection.getLatestBlockhash();
  built.tx.feePayer = creator.publicKey; built.tx.recentBlockhash = blockhash;
  built.tx.partialSign(...built.signers, creator);
  const size = built.tx.serialize().length;
  check("the launch fits in one transaction", size <= 1232, `${size} bytes of 1232`);
}
await amm.send(connection, creator.publicKey, built, sender(creator));
const raw = (await connection.getAccountInfo(built.pool.address)).data;
let curve = { ...amm.parsePool(built.pool.address, raw), progA: amm.TOKEN, progB: amm.TOKEN };
check("the curve holds the whole supply against a virtual reserve", curve.resA === supply && curve.resB === 0n && curve.virtB === virtB && amm.isCurve(curve));
const mintInfo = (await connection.getAccountInfo(curve.mintA)).data;
check("no more can be minted", mintInfo.readUInt32LE(0) === 0, "mint authority none");
const [md] = PublicKey.findProgramAddressSync([Buffer.from("metadata"), amm.METADATA_PROGRAM.toBuffer(), curve.mintA.toBuffer()], amm.METADATA_PROGRAM);
const mdData = (await connection.getAccountInfo(md))?.data;
check("the token has its name and symbol", !!mdData && mdData.includes(Buffer.from("Lean Test Coin")) && mdData.includes(Buffer.from("LTC")));

// a buyer, paying SOL
const buyer = Keypair.generate();
await connection.confirmTransaction(await connection.requestAirdrop(buyer.publicKey, 20 * LAMPORTS_PER_SOL), "confirmed");
pool = await stakePool();
const q = sp.buyQuote(pool, curve, 2_000_000_000n);
await amm.send(connection, buyer.publicKey, sp.buyTx(program, pool, curve, buyer.publicKey, 2_000_000_000n, amm.atLeast(q.out, 50)), sender(buyer));
const tokAta = amm.ataOf(buyer.publicKey, curve.mintA, amm.TOKEN);
const got = await tokenBalance(tokAta);
check("2 SOL buys what the curve says", got === q.out, `${(Number(got) / 1e6 / 1e9 * 100).toFixed(3)}% of the supply`);
curve = { ...amm.parsePool(curve.address, (await connection.getAccountInfo(curve.address)).data), progA: amm.TOKEN, progB: amm.TOKEN };
const firstPrice = Number(virtB) / Number(supply), price = Number(curve.resB + curve.virtB) / Number(curve.resA);
check("the price rose along the curve", price > firstPrice, `×${(price / firstPrice).toFixed(4)}`);

// half of it back, for SOL
pool = await stakePool();
const half = got / 2n;
const s = sp.sellQuote(pool, curve, half);
const minL = amm.atLeast(s.lsol, 50);
const sol0 = BigInt(await connection.getBalance(buyer.publicKey));
await amm.send(connection, buyer.publicKey, sp.sellTx(program, pool, curve, buyer.publicKey, half, minL), sender(buyer));
const solGot = BigInt(await connection.getBalance(buyer.publicKey)) - sol0;
const expect = sp.withdrawQuote(pool, minL);
check("selling half returns SOL, less lSOL's 0.1% withdrawal fee", solGot > expect - 20_000n && solGot <= expect, `${Number(solGot) / 1e9} SOL`);
console.log(failed ? `${failed} FAILED` : "all passed");
process.exit(failed ? 1 : 0);
