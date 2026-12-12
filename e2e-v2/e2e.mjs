// node e2e-v2/e2e.mjs <program id>   (HELIUS_DEVNET_RPC_URL in the environment; npm install in e2e-v2 first)
// Lean AMM v2 end to end on devnet, from the devnet deployer (devnet SOL only) and a fresh trader it funds:
//  1. a pool of a Token-2022 token with a 1% transfer fee and a permanent delegate (A) and an SPL token (B), 2% LP fee:
//     swaps both ways checked to the unit against the formulas, a second position added, fees claimed, liquidity
//     removed, part of the first position locked for ever (and refused when removed), the protocol fee claimed to the
//     devnet fee destination (the deployer), the books checked against the vaults after every step;
//  2. an adjustable pool on a price range: Adjust moves the price, a second position is refused, a lock ends Adjust.
// The RPC URL holds a key: it is never printed or logged; every line is scrubbed of it. Signatures go to
// e2e-v2/devnet-e2e.log.
import { readFileSync, appendFileSync, writeFileSync, mkdirSync, existsSync } from 'fs';
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, ComputeBudgetProgram } from '@solana/web3.js';

const RPC = process.env.HELIUS_DEVNET_RPC_URL;
if (!RPC) { console.error('set HELIUS_DEVNET_RPC_URL'); process.exit(1); }
const scrub = (x) => String(x).split(RPC).join('<rpc>').replace(/api-key=[^&\s"']+/gi, 'api-key=<scrubbed>');
for (const m of ['log', 'error', 'warn']) { const f = console[m].bind(console); console[m] = (...a) => f(...a.map((x) => (typeof x === 'string' ? scrub(x) : x instanceof Error ? scrub(x.stack ?? x.message) : x))); }
process.on('uncaughtException', (e) => { console.error(scrub(e?.stack ?? e)); process.exit(1); });
process.on('unhandledRejection', (e) => { console.error(scrub(e?.stack ?? e)); process.exit(1); });

const PROG = new PublicKey(process.argv[2]);
const KEYS = '/home/ubuntu/.config/lean-launch/devnet';
const LOG = new URL('./devnet-e2e.log', import.meta.url);
const TOKEN = new PublicKey('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA');
const T22 = new PublicKey('TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb');
const ATA = new PublicKey('ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL');
const c = new Connection(RPC, 'confirmed');
const load = (f) => Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(f, 'utf8'))));
const deployer = load(`${KEYS}/deployer.json`);
const FEE_DEST = deployer.publicKey; // the devnet build's protocol fee destination (scripts/keys-v2.mjs)
const log = (s) => { s = scrub(s); console.log(s); appendFileSync(LOG, s + '\n'); };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const B = BigInt;
let fails = 0, passes = 0;
const check = (what, ok, detail = '') => { if (ok) passes++; else fails++; log(`  ${ok ? 'ok  ' : 'FAIL'} ${what}${detail ? ` (${detail})` : ''}`); };
const WDIR = '/home/ubuntu/.config/lean-amm-v2/devnet/e2e';
if (!existsSync(WDIR)) mkdirSync(WDIR, { recursive: true, mode: 0o700 });
const wallet = (name) => { const kp = Keypair.generate(); writeFileSync(`${WDIR}/${name}-${kp.publicKey.toBase58().slice(0, 8)}.json`, JSON.stringify([...kp.secretKey]), { mode: 0o600 }); return kp; };
const retry = async (f, n = 20) => { for (let i = 0; ; i++) { try { return await f(); } catch (e) { if (i >= n || /custom program error|simulation failed|insufficient/i.test(String(e))) throw e; await sleep(1500 * (i + 1)); } } };

async function send(label, ixs, signers = [], { expectFail = false } = {}) {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_000_000 }), ...ixs);
  tx.feePayer = deployer.publicKey;
  const all = [deployer, ...signers.filter((s) => !s.publicKey.equals(deployer.publicKey))];
  tx.recentBlockhash = (await retry(() => c.getLatestBlockhash('confirmed'))).blockhash;
  tx.sign(...all);
  try {
    const sig = await retry(() => c.sendRawTransaction(tx.serialize(), { skipPreflight: false }));
    await retry(() => c.confirmTransaction(sig, 'confirmed'));
    log(`[${label}] ${sig}`);
    if (expectFail) check(`${label}: refused`, false, 'it went through');
    return sig;
  } catch (e) {
    const m = String(e.message ?? e).match(/custom program error: (0x[0-9a-f]+)/);
    if (expectFail) { check(`${label}: refused (${m ? 'error ' + parseInt(m[1], 16) : 'refused'})`, true); return null; }
    log(`[${label}] FAILED: ${e.message}`); if (e.logs) log(e.logs.slice(-8).map((x) => '    ' + x).join('\n'));
    throw e;
  }
}
const acct = async (k) => retry(() => c.getAccountInfo(k, 'confirmed'));
const u64 = (d, o) => d.readBigUInt64LE(o);
const bal = async (k) => { const a = await acct(k); return a ? u64(a.data, 64) : 0n; };
const le = (...xs) => Buffer.concat(xs.map((x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(B(x)); return b; }));
const w = (k) => ({ pubkey: k, isSigner: false, isWritable: true });
const ro = (k) => ({ pubkey: k, isSigner: false, isWritable: false });
const ws = (k) => ({ pubkey: k, isSigner: true, isWritable: true });
const rs = (k) => ({ pubkey: k, isSigner: true, isWritable: false });
const ataOf = (mint, owner, prog) => PublicKey.findProgramAddressSync([owner.toBuffer(), prog.toBuffer(), mint.toBuffer()], ATA)[0];
const ataIx = (mint, owner, prog) => new TransactionInstruction({ programId: ATA, data: Buffer.from([1]),
  keys: [ws(deployer.publicKey), w(ataOf(mint, owner, prog)), ro(owner), ro(mint), ro(SystemProgram.programId), ro(prog)] });
const rent = async (n) => retry(() => c.getMinimumBalanceForRentExemption(n));
async function createAccount(kp, len, owner) {
  return SystemProgram.createAccount({ fromPubkey: deployer.publicKey, newAccountPubkey: kp.publicKey, lamports: await rent(len), space: len, programId: owner });
}

/** A mint: SPL Token, or Token-2022 with a 1% transfer fee (at most 1,000,000 units) and a permanent delegate. */
async function makeMint(t22, delegate) {
  const kp = Keypair.generate();
  const prog = t22 ? T22 : TOKEN;
  const pk = deployer.publicKey.toBuffer();
  const ixs = [];
  let len = 82;
  if (t22) {
    len = 166 + 4 + 108 + 4 + 32;
    ixs.push(await createAccount(kp, len, prog));
    ixs.push(new TransactionInstruction({ programId: prog, keys: [w(kp.publicKey)],
      data: Buffer.concat([Buffer.from([26, 0, 1]), pk, Buffer.from([1]), pk, Buffer.from([100, 0]), le(1_000_000)]) }));
    ixs.push(new TransactionInstruction({ programId: prog, keys: [w(kp.publicKey)], data: Buffer.concat([Buffer.from([35]), delegate.toBuffer()]) }));
  } else ixs.push(await createAccount(kp, len, prog));
  ixs.push(new TransactionInstruction({ programId: prog, keys: [w(kp.publicKey)], data: Buffer.concat([Buffer.from([20, 6]), pk, Buffer.from([0])]) }));
  await send(`mint ${t22 ? 'Token-2022 (transfer fee, permanent delegate)' : 'SPL Token'}`, ixs, [kp]);
  return { mint: kp.publicKey, prog };
}
const mintTo = (m, to, amount) => new TransactionInstruction({ programId: m.prog, keys: [w(m.mint), w(to), rs(deployer.publicKey)], data: Buffer.concat([Buffer.from([7]), le(amount)]) });

/** An NFT mint for a position of the pool whose authority is `auth`. */
async function nftMint(auth, owner) {
  const kp = Keypair.generate();
  const ixs = [await createAccount(kp, 82, TOKEN),
    new TransactionInstruction({ programId: TOKEN, keys: [w(kp.publicKey)], data: Buffer.concat([Buffer.from([20, 0]), auth.toBuffer(), Buffer.from([0])]) }),
    ataIx(kp.publicKey, owner, TOKEN)];
  await send('position NFT mint', ixs, [kp]);
  return { nft: kp.publicKey, nftAcct: ataOf(kp.publicKey, owner, TOKEN) };
}

function cfgBytes(bump, o) {
  const d = Buffer.alloc(96);
  d[0] = 0; d[1] = bump; d[2] = (o.adjustable ? 1 : 0) | 2; d[3] = o.mode ?? 0; d[4] = 0; d[5] = 0; d[6] = 0; d[7] = 0;
  le(o.cliff, 0, 0, 0, 0, o.va ?? 0, o.vb ?? 0, o.sendA, o.sendB).copy(d, 8);
  return d;
}

async function openPool(A, Bm, o) {
  const poolKp = Keypair.generate(), posKp = Keypair.generate();
  const [auth, bump] = PublicKey.findProgramAddressSync([Buffer.from('auth'), poolKp.publicKey.toBuffer()], PROG);
  await send('vaults (the authority\'s associated accounts)', [ataIx(A.mint, auth, A.prog), ataIx(Bm.mint, auth, Bm.prog)]);
  const { nft, nftAcct } = await nftMint(auth, deployer.publicKey);
  const p = { key: poolKp.publicKey, auth, A, B: Bm, va: ataOf(A.mint, auth, A.prog), vb: ataOf(Bm.mint, auth, Bm.prog) };
  const ix = new TransactionInstruction({ programId: PROG, data: cfgBytes(bump, o), keys: [ws(deployer.publicKey), ws(p.key), ro(auth), ro(A.mint), ro(Bm.mint), w(p.va), w(p.vb),
    ws(posKp.publicKey), w(nft), w(nftAcct), w(ataOf(A.mint, deployer.publicKey, A.prog)), w(ataOf(Bm.mint, deployer.publicKey, Bm.prog)), ro(TOKEN), ro(A.prog), ro(Bm.prog)] });
  await send(`CreatePool${o.adjustable ? ' (adjustable, on a range)' : ''}`, [await createAccount(poolKp, 1024, PROG), await createAccount(posKp, 320, PROG), ix], [poolKp, posKp]);
  return { p, q: { key: posKp.publicKey, nft, nftAcct, owner: deployer } };
}
async function state(p) {
  const d = (await acct(p.key)).data;
  return { resA: u64(d, 176), resB: u64(d, 184), virtA: u64(d, 192), virtB: u64(d, 200), liq: u64(d, 208), perm: u64(d, 216), owedA: u64(d, 256), owedB: u64(d, 264),
    protoA: u64(d, 272), protoB: u64(d, 280), riskA: d.readUInt32LE(376), riskB: d.readUInt32LE(380), adjustable: d[12] };
}
async function books(p, label) {
  const s = await state(p);
  const [a, b] = [await bal(p.va), await bal(p.vb)];
  check(`${label}: each vault holds at least reserve + LP fees owed + protocol fees`, a >= s.resA + s.owedA + s.protoA && b >= s.resB + s.owedB + s.protoB,
    `A ${a} vs ${s.resA + s.owedA + s.protoA}, B ${b} vs ${s.resB + s.owedB + s.protoB}`);
}
const posKeys = (p, q, ua, ub) => [ws(q.owner.publicKey), w(p.key), ro(p.auth), w(q.key), ro(q.nftAcct), ro(p.A.mint), ro(p.B.mint), w(p.va), w(p.vb), w(ua), w(ub), ro(p.A.prog), ro(p.B.prog)];
const swapIx = (p, user, aToB, uin, uout, amount, minOut) => new TransactionInstruction({ programId: PROG,
  keys: [ws(user), w(p.key), ro(p.auth), ro(aToB ? p.A.mint : p.B.mint), ro(aToB ? p.B.mint : p.A.mint), w(aToB ? p.va : p.vb), w(aToB ? p.vb : p.va), w(uin), w(uout),
    ro(aToB ? p.A.prog : p.B.prog), ro(aToB ? p.B.prog : p.A.prog)],
  data: Buffer.concat([Buffer.from([3, aToB ? 0 : 1]), le(amount, minOut), Buffer.from([0, 0])]) });
const protoRate = (f) => (f < 5_000_000n ? f / 2n : f <= 10_000_000n ? 2_500_000n : 2_500_000n + (f - 10_000_000n) / 10n);
const ceil = (a, b) => (a + b - 1n) / b;

async function main() {
  log(`\n== ${new Date().toISOString()} Lean AMM v2 on devnet, program ${PROG.toBase58()}`);
  const delegate = wallet('delegate');
  const A = await makeMint(true, delegate.publicKey);
  const Bm = await makeMint(false);
  const [ca, cb] = [ataOf(A.mint, deployer.publicKey, A.prog), ataOf(Bm.mint, deployer.publicKey, Bm.prog)];
  await send('creator\'s token accounts, minted', [ataIx(A.mint, deployer.publicKey, A.prog), ataIx(Bm.mint, deployer.publicKey, Bm.prog),
    mintTo(A, ca, 10_000_000_000_000n), mintTo(Bm, cb, 10_000_000_000_000n)]);
  // 1. the pool
  const LP = 20_000_000n;
  const { p, q } = await openPool(A, Bm, { cliff: LP, sendA: 1_000_000_000_000n, sendB: 4_000_000_000_000n });
  let s = await state(p);
  check('CreatePool: reserve A is what arrived (1% transfer fee withheld, at most 1,000,000)', s.resA === 1_000_000_000_000n - 1_000_000n, `${s.resA}`);
  check('CreatePool: the pool records the transfer fee (bit 1) and the permanent delegate (bit 12) of A', s.riskA === ((1 << 1) | (1 << 12)), `${s.riskA}`);
  check('CreatePool: the pool records the permanent delegate\'s address', new PublicKey((await acct(p.key)).data.subarray(424, 456)).equals(delegate.publicKey));
  await books(p, 'CreatePool');
  const trader = wallet('trader');
  const [ta, tb] = [ataOf(A.mint, trader.publicKey, A.prog), ataOf(Bm.mint, trader.publicKey, Bm.prog)];
  await send('trader funded', [SystemProgram.transfer({ fromPubkey: deployer.publicKey, toPubkey: trader.publicKey, lamports: 50_000_000 }),
    ataIx(A.mint, trader.publicKey, A.prog), ataIx(Bm.mint, trader.publicKey, Bm.prog), mintTo(A, ta, 100_000_000_000n), mintTo(Bm, tb, 400_000_000_000n)]);
  // A → B: 10,000,000,000 sent, 1% transfer fee (capped at 1,000,000) withheld, fee on B
  s = await state(p);
  const amt = 10_000_000_000n, net = amt - 1_000_000n;
  const g = net * s.resB / (s.resA + net), tot = ceil(g * LP, 1_000_000_000n), pf = ceil(g * protoRate(LP), 1_000_000_000n);
  let b0 = await bal(tb);
  await send('Swap A→B', [swapIx(p, trader.publicKey, true, ta, tb, amt, g - tot)], [trader]);
  check('Swap A→B: the trader got the formula\'s amount (on what arrived, exactly the pool\'s 2% fee)', (await bal(tb)) - b0 === g - tot, `${(await bal(tb)) - b0} vs ${g - tot}`);
  const s1 = await state(p);
  check('Swap A→B: the protocol\'s 0.35% of the gross carved out of the 2%, the LPs the rest', s1.protoB - s.protoB === pf && s1.owedB - s.owedB === tot - pf, `${s1.protoB - s.protoB} vs ${pf}`);
  await books(p, 'Swap A→B');
  await send('Swap with a minimum above what arrives', [swapIx(p, trader.publicKey, false, tb, ta, 1_000_000_000n, 10_000_000_000n)], [trader], { expectFail: true });
  b0 = await bal(ta);
  await send('Swap B→A', [swapIx(p, trader.publicKey, false, tb, ta, 40_000_000_000n, 1n)], [trader]);
  check('Swap B→A: paid', (await bal(ta)) > b0);
  await books(p, 'Swap B→A');
  // a second position: the trader's
  const kp2 = Keypair.generate();
  const n2 = await nftMint(p.auth, trader.publicKey);
  await send('CreatePosition (the trader\'s)', [await createAccount(kp2, 320, PROG), new TransactionInstruction({ programId: PROG, data: Buffer.from([8]),
    keys: [ws(trader.publicKey), w(p.key), ro(p.auth), ws(kp2.publicKey), w(n2.nft), w(n2.nftAcct), ro(TOKEN)] })], [trader, kp2]);
  const q2 = { key: kp2.publicKey, nft: n2.nft, nftAcct: n2.nftAcct, owner: trader };
  await send('AddLiquidity (the trader)', [new TransactionInstruction({ programId: PROG, keys: posKeys(p, q2, ta, tb), data: Buffer.concat([Buffer.from([1]), le(10_000_000_000n, 40_000_000_000n, 1n), Buffer.from([0, 0])]) })], [trader]);
  const l2 = u64((await acct(q2.key)).data, 72);
  check('AddLiquidity: the trader\'s position has liquidity', l2 > 0n, `${l2}`);
  await books(p, 'AddLiquidity');
  await send('Swap A→B again', [swapIx(p, trader.publicKey, true, ta, tb, 5_000_000_000n, 1n)], [trader]);
  b0 = await bal(cb);
  await send('ClaimFees (the creator)', [new TransactionInstruction({ programId: PROG, keys: posKeys(p, q, ca, cb), data: Buffer.from([4, 0, 0]) })]);
  check('ClaimFees: the creator got LP fees in B', (await bal(cb)) > b0, `${(await bal(cb)) - b0}`);
  await send('ClaimFees by someone else naming the creator\'s position', [new TransactionInstruction({ programId: PROG, keys: posKeys(p, { ...q, owner: trader }, ta, tb), data: Buffer.from([4, 0, 0]) })], [trader], { expectFail: true });
  await send('RemoveLiquidity (the trader, all of it)', [new TransactionInstruction({ programId: PROG, keys: posKeys(p, q2, ta, tb), data: Buffer.concat([Buffer.from([2]), le(l2, 0, 0), Buffer.from([0, 0])]) })], [trader]);
  await books(p, 'RemoveLiquidity');
  const lq = u64((await acct(q.key)).data, 72);
  await send('Lock a tenth of the creator\'s position for ever', [new TransactionInstruction({ programId: PROG, keys: [ws(deployer.publicKey), w(p.key), w(q.key), ro(q.nftAcct)], data: Buffer.concat([Buffer.from([5]), le(lq / 10n, 0, 0, 0, 0, 0)]) })]);
  check('Lock: the pool counts it', (await state(p)).perm === lq / 10n);
  const left = u64((await acct(q.key)).data, 72);
  await send('RemoveLiquidity of the locked tenth', [new TransactionInstruction({ programId: PROG, keys: posKeys(p, q, ca, cb), data: Buffer.concat([Buffer.from([2]), le(left + 1n, 0, 0), Buffer.from([0, 0])]) })], [], { expectFail: true });
  // the protocol fee to the devnet fee destination
  const destB = ataOf(Bm.mint, FEE_DEST, Bm.prog);
  s = await state(p);
  b0 = await bal(destB);
  await send('ClaimProtocol B (to the devnet fee destination)', [new TransactionInstruction({ programId: PROG, data: Buffer.from([6, 1, 0]),
    keys: [w(p.key), ro(p.auth), ro(Bm.mint), w(p.vb), w(destB), ro(Bm.prog)] })]);
  check('ClaimProtocol: the protocol fee arrived', (await bal(destB)) - b0 === s.protoB, `${(await bal(destB)) - b0} vs ${s.protoB}`);
  await books(p, 'ClaimProtocol');
  // 2. an adjustable pool on a range (two SPL tokens)
  const X = await makeMint(false), Y = await makeMint(false);
  const [cx, cy] = [ataOf(X.mint, deployer.publicKey, TOKEN), ataOf(Y.mint, deployer.publicKey, TOKEN)];
  await send('tokens for the adjustable pool', [ataIx(X.mint, deployer.publicKey, TOKEN), ataIx(Y.mint, deployer.publicKey, TOKEN), mintTo(X, cx, 10_000_000_000_000n), mintTo(Y, cy, 10_000_000_000_000n)]);
  const r2 = await openPool(X, Y, { adjustable: true, cliff: 3_000_000n, va: 2_000_000_000_000n, vb: 1_000_000_000_000n, sendA: 1_000_000_000_000n, sendB: 1_000_000_000_000n });
  s = await state(r2.p);
  check('adjustable pool: flagged on chain (byte 12)', s.adjustable === 1);
  const kp3 = Keypair.generate();
  const n3 = await nftMint(r2.p.auth, trader.publicKey);
  await send('CreatePosition in an adjustable pool', [await createAccount(kp3, 320, PROG), new TransactionInstruction({ programId: PROG, data: Buffer.from([8]),
    keys: [ws(trader.publicKey), w(r2.p.key), ro(r2.p.auth), ws(kp3.publicKey), w(n3.nft), w(n3.nftAcct), ro(TOKEN)] })], [trader, kp3], { expectFail: true });
  await send('Adjust: price ×4 (A halved, B doubled), range moved', [new TransactionInstruction({ programId: PROG, keys: posKeys(r2.p, r2.q, cx, cy),
    data: Buffer.concat([Buffer.from([7]), le(s.resA / 2n, s.resB * 2n, 500_000_000_000n, 2_000_000_000_000n), Buffer.from([0, 0])]) })]);
  const s2 = await state(r2.p);
  check('Adjust: reserves and virtual reserves are the targets', s2.resA === s.resA / 2n && s2.resB === s.resB * 2n && s2.virtA === 500_000_000_000n && s2.virtB === 2_000_000_000_000n);
  await books(r2.p, 'Adjust');
  await send('Lock one unit of the adjustable pool\'s position for ever', [new TransactionInstruction({ programId: PROG, keys: [ws(deployer.publicKey), w(r2.p.key), w(r2.q.key), ro(r2.q.nftAcct)], data: Buffer.concat([Buffer.from([5]), le(1, 0, 0, 0, 0, 0)]) })]);
  await send('Adjust after a lock', [new TransactionInstruction({ programId: PROG, keys: posKeys(r2.p, r2.q, cx, cy),
    data: Buffer.concat([Buffer.from([7]), le(s2.resA, s2.resB, 0, 0), Buffer.from([0, 0])]) })], [], { expectFail: true });
  // what is left of the trader's SOL goes back
  const lamports = await retry(() => c.getBalance(trader.publicKey));
  if (lamports > 10_000) await send('trader\'s SOL back', [SystemProgram.transfer({ fromPubkey: trader.publicKey, toPubkey: deployer.publicKey, lamports })], [trader]);
  log(`== ${passes} checks passed, ${fails} failed`);
  process.exit(fails ? 1 : 0);
}
main();
