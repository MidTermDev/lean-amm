// AMM v2 wallet adapter. Pass the configured program for every operation.
// No endpoint, signing or broadcasting here. Hook routes simulate before return.
// Instruction layouts follow LeanAmmV2/Program.lean and tests-v2/src/amm.rs.
import {
  ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction,
} from "@solana/web3.js";
import { Buffer } from "buffer";
import { TOKEN, WSOL, ataOf, authority, createAtaIx } from "./amm.js";
import {
  programKey, verifyPool, inspectPair, inspectLaunchPair, validateLaunchQuote, fetchPool, refreshOwned, POOL_SIZE, POSITION_SIZE,
} from "./v2accounts.js";
import { U64, requireU64, pointOf, previewOpen, quoteSwap, quoteAdd, quoteRemove, transferFee } from "./v2.js";
import { V2_ENABLED } from "./v2deployment.js";
import { readDeployment } from "./v2verify.js";
import { resolveHookSwap, simulateHookSwap } from "./v2hooks.js";

export { fetchPools, fetchPool, fetchPositions, inspectPair, readMint } from "./v2accounts.js";
export { previewOpen, quoteSwap, quoteAdd, quoteRemove, positionState, pointOf, protocolRate, feeRate } from "./v2.js";

export async function verifyDeployment(connection) {
  if (!V2_ENABLED) throw Error("AMM v2 is disabled for this release");
  return readDeployment(connection);
}

const check = (ok, reason) => { if (!ok) throw Error(reason); };
const ro = pubkey => ({ pubkey, isWritable: false, isSigner: false });
const w = pubkey => ({ pubkey, isWritable: true, isSigner: false });
const ws = pubkey => ({ pubkey, isWritable: true, isSigner: true });
const ix = (programId,keys,data) => new TransactionInstruction({ programId, keys, data: Buffer.from(data) });
const pack = (...values) => {
  const bytes = Buffer.alloc(values.length * 8);
  values.forEach((v,i) => bytes.writeBigUInt64LE(requireU64(v,"instruction amount"), i*8));
  return bytes;
};

function compute(units, priority) {
  check(Number.isSafeInteger(priority) && priority >= 0, "Invalid priority fee");
  const limit = ComputeBudgetProgram.setComputeUnitLimit({ units });
  return priority ? [limit, ComputeBudgetProgram.setComputeUnitPrice({ microLamports: priority })] : [limit];
}

// A pool creation needs three signatures and can approach the packet limit,
// especially with two token programs and a SOL transfer. Probe an unsigned
// copy. Never split a deposit into independently confirmed transactions.
function build(user, ixs, signers, units, priority, allowDefaultBudget = false) {
  const instructions = [...compute(units, priority), ...ixs];
  const wireSize = all => {
    const probe = new Transaction({ feePayer: user, recentBlockhash: PublicKey.default.toBase58() }).add(...all);
    const message = probe.compileMessage();
    return 1 + 64 * message.header.numRequiredSignatures + message.serialize().length;
  };
  let size = wireSize(instructions);
  // With no priority fee the runtime's per-instruction default gives this
  // multi-instruction creation enough budget without another program ID.
  if (size > 1232 && allowDefaultBudget && !priority) {
    instructions.shift();
    size = wireSize(instructions);
  }
  check(size <= 1232, priority ? "Transaction too large. Try again without a priority fee." :
    "This transaction exceeds the Solana packet limit.");
  return { tx: new Transaction({feePayer:user}).add(...instructions), signers, size };
}

function rent(connection, size) {
  return connection.getMinimumBalanceForRentExemption(size,"confirmed").then(value => {
    check(Number.isSafeInteger(value) && value > 0, "Read the current account rent");
    return value;
  });
}

const allocate = (user, kp, space, programId, lamports) => SystemProgram.createAccount({
  fromPubkey:user, newAccountPubkey:kp.publicKey, space, programId, lamports,
});
const closeNative = (account,user) => ix(TOKEN,[w(account),w(user),ro(user)],[9]);
const fundNative = (user,address,amount) => [
  SystemProgram.transfer({ fromPubkey:user, toPubkey:address, lamports:amount }),
  ix(TOKEN,[w(address)],[17]),
];

// An isolated temporary native account leaves any existing wrapped SOL
// account untouched. Use the cluster's current rent exemption amount.
function tokenAccounts(pool, user, sendA, sendB) {
  const before = [], after = [], signers = [];
  const account = (mint, program, amount) => {
    if (!mint.equals(WSOL)) {
      if (!amount) before.push(createAtaIx(user,user,mint,program));
      return ataOf(user,mint,program);
    }
    check(program.equals(TOKEN) && Number.isSafeInteger(pool.nativeRent) && pool.nativeRent > 0,
      "Read the current SOL account rent");
    const kp = Keypair.generate(), address = kp.publicKey;
    signers.push(kp);
    before.push(allocate(user,kp,165,TOKEN,pool.nativeRent),
      ix(TOKEN,[w(address),ro(WSOL)],[18,...user.toBytes()])); // InitializeAccount3
    if (amount) before.push(...fundNative(user,address,amount));
    after.push(closeNative(address,user));
    return address;
  };
  const a = account(pool.mintA,pool.progA,sendA), b = account(pool.mintB,pool.progB,sendB);
  return { a, b, before, after, signers };
}

function compareReview(previous, current) {
  check(previous.hookReview === current.hookReview, "Transfer-hook account list changed. Review this pool again.");
  for (const side of ["A","B"]) {
    const a = previous["info"+side], b = current["info"+side];
    check(a && b && a.mint.equals(b.mint) && a.program.equals(b.program) && a.decimals === b.decimals &&
      a.flags === b.flags && a.warnings.join("\n") === b.warnings.join("\n") &&
      a.fee?.bps === b.fee?.bps && a.fee?.maximum === b.fee?.maximum,
      "Token details changed. Refresh and review the mint permissions and fees.");
  }
}

function usable(program,pool) {
  verifyPool(program,pool);
  check(!pool.blocked && !pool.impaired, pool.blocked || "Vault shortfall");
  check(pool.progA.equals(pool.infoA.program) && pool.progB.equals(pool.infoB.program) &&
    pool.mintA.equals(pool.infoA.mint) && pool.mintB.equals(pool.infoB.mint), "Inconsistent mint details");
  check(!pool.infoA.blocked && !pool.infoB.blocked, "Review the token extensions");
}

export function swapTx(program, pool, user, aToB, amount, minOut, priority = 0) {
  return swapDraft(program,pool,user,aToB,amount,minOut,priority);
}

function swapDraft(program,pool,user,aToB,amount,minOut,priority,extras=null) {
  const id = programKey(program), payer = new PublicKey(user);
  usable(id,pool);
  const hooked = !!(pool.infoA.authorities.transferHook || pool.infoB.authorities.transferHook);
  check(hooked === !!extras, "Use refreshSwapTx to verify and simulate transfer hooks.");
  const [extraIn,extraOut] = extras || [[],[]];
  const q = quoteSwap(pool,aToB,requireU64(amount,"input amount"));
  check(q && requireU64(minOut,"minimum output") > 0n && q.received >= minOut,
    "The swap no longer meets the minimum received");
  const { mintA, mintB, vaultA, vaultB, progA, progB } = pool;
  const a = tokenAccounts(pool,payer,aToB ? amount : 0n,aToB ? 0n : amount);
  const [mi,mo,vi,vo,ui,uo,pi,po] = aToB
    ? [mintA,mintB,vaultA,vaultB,a.a,a.b,progA,progB]
    : [mintB,mintA,vaultB,vaultA,a.b,a.a,progB,progA];
  const instruction = ix(id, [ws(payer),w(pool.address),ro(pool.auth),ro(mi),ro(mo),w(vi),w(vo),
    w(ui),w(uo),ro(pi),ro(po),...extraIn,...extraOut],
    [3,aToB ? 0 : 1,...pack(amount,minOut),extraIn.length,extraOut.length]);
  return { ...build(payer,[...a.before,instruction,...a.after],a.signers,300000,priority), quote:q };
}

export async function refreshSwapTx(connection,program,pool,user,aToB,amount,minOut,priority=0) {
  verifyPool(programKey(program),pool);
  const fresh = await fetchPool(connection,program,pool.address);
  compareReview(pool,fresh);
  if (!fresh.hooks) return swapTx(program,fresh,user,aToB,amount,minOut,priority);
  usable(programKey(program),fresh);
  const state = await resolveHookSwap(connection,fresh,new PublicKey(user),aToB);
  const draft = swapDraft(program,fresh,user,aToB,amount,minOut,priority,state.extras);
  const hookSimulation = await simulateHookSwap(connection,fresh,draft,state,amount,aToB);
  return { ...draft,hookSimulation };
}

async function newPosition(connection,program,user,pool,auth) {
  const [posRent, mintRent] = await Promise.all([rent(connection,POSITION_SIZE),rent(connection,82)]);
  // A new position already signs. Using it as a unique seed base for the
  // SPL mint saves a fourth signature and 20 bytes in the creation packet.
  // The pool PDA remains the mint authority until the single NFT is minted.
  const pos = Keypair.generate();
  const nft = await PublicKey.createWithSeed(pos.publicKey,"nft",TOKEN);
  const nftAccount = ataOf(user,nft,TOKEN);
  const instructions = [
    allocate(user,pos,POSITION_SIZE,program,posRent),
    SystemProgram.createAccountWithSeed({ fromPubkey:user, newAccountPubkey:nft, basePubkey:pos.publicKey,
      seed:"nft", lamports:mintRent, space:82, programId:TOKEN }),
    ix(TOKEN,[w(nft)],[20,0,...auth.toBytes(),0]), // InitializeMint2, no freeze authority
    createAtaIx(user,user,nft,TOKEN),
  ];
  return { position: {address:pos.publicKey,pool,nft,nftAccount,owner:user},
    instructions, signers:[pos] };
}

function createData(bump, t) {
  const data = Buffer.alloc(96);
  data[1] = bump;
  data[2] = Number(t.adjustable) | Number(t.byTime) << 1;
  data[3] = t.mode;
  data[4] = t.schedule;
  data[5] = Number(t.dynamic);
  pack(t.cliff,t.periods,t.frequency,t.reduction,t.activation,t.virtualA,t.virtualB,t.sendA,t.sendB).copy(data,8);
  [t.compound,t.filter,t.decay,t.dynamicReduction].forEach((n,i) => data.writeUInt16LE(n,80+2*i));
  data.writeUInt32LE(t.maxVolatility,88);
  data.writeUInt32LE(t.control,92);
  return data;
}

export async function openPoolTx(connection, program, user, mintA, mintB, terms, priority = 0, reviewedPair = null) {
  return createPool(connection,programKey(program),new PublicKey(user),
    inspectPair(connection,mintA,mintB),terms,priority,reviewedPair);
}

export function validateLaunchTerms(terms) {
  const fields = ["sendA","sendB","virtualA","virtualB","cliff","byTime","adjustable","mode",
    "activation","schedule","frequency","periods","reduction"];
  check(terms && terms.sendB === 0n && terms.byTime === true && terms.adjustable === false && terms.mode === 1 &&
    Object.keys(terms).every(k => fields.includes(k)), "Unsupported launch terms.");
  const t = { activation:0n, schedule:0, frequency:0n, periods:0n, reduction:0n, ...terms };
  for (const k of ["sendA","virtualA","virtualB","cliff","activation","frequency","periods","reduction"]) {
    requireU64(t[k], "launch " + k);
  }
  check(t.sendA > 0n && t.sendA + t.virtualA <= U64, "Supply plus virtual base must fit the pool reserve.");
  check(t.virtualB > 0n, "A positive virtual quote reserve is required.");
  check((t.sendA + t.virtualA) * t.virtualB >= 1000000n, "The initial position needs at least 1,000 liquidity units.");
  check(t.cliff >= 500000n && t.cliff <= 890000000n, "Pool fees range from 0.05% to 89%.");
  check(t.schedule === 0 || t.schedule === 1, "Choose a flat or linear launch fee.");
  if (t.schedule === 0) {
    check(!t.periods && !t.frequency && !t.reduction, "A flat fee cannot include a reduction schedule.");
  } else {
    check(t.periods > 0n && t.periods <= 65535n && t.frequency > 0n && t.reduction > 0n &&
      t.frequency * t.periods <= U64, "Invalid linear fee schedule.");
    check(t.cliff - t.periods * t.reduction >= 500000n, "The ending fee must be at least 0.05%.");
  }
  return t;
}

// Issuance, revocation and the one-sided deposit always share a transaction.
// In the two-approval flow the new mint already exists but must still be empty.
export async function openLaunchPoolTx(connection,program,payer,mint,quote,terms,expectedQuote=null,existing=null) {
  const id = programKey(program), user = new PublicKey(payer), base = new PublicKey(mint), b = new PublicKey(quote);
  check(![user, id, base].some(k => b.equals(k)), "Use a pinned or reviewed quote mint distinct from the payer, program and new token.");
  const t = validateLaunchTerms(terms);
  const pairRead = existing ? inspectPair(connection,base,b).then(pair => {
    check(pair.progA.equals(TOKEN) && pair.decA === 6 && pair.infoA.supply === 0n &&
      pair.infoA.mintAuthority?.equals(user) && !pair.infoA.authorities.freeze,
      "The original mint must still be empty and controlled by your wallet.");
    validateLaunchQuote(pair.infoB, expectedQuote);
    return pair;
  }) : inspectLaunchPair(connection,base,b,t.sendA,expectedQuote);
  return createPool(connection,id,user,pairRead,t,existing?.priority ?? 0,existing?.reviewedPair ?? null);
}

async function createPool(connection,id,payer,pairRead,terms,priority,reviewedPair) {
  const kp = Keypair.generate(), address = kp.publicKey;
  const [auth,bump] = authority(id,address);
  const [pair, pRent, next] = await Promise.all([pairRead,
    rent(connection,POOL_SIZE), newPosition(connection,id,payer,address,auth)]);
  if (reviewedPair) compareReview(reviewedPair,pair);
  const preview = previewOpen(pair,terms), t = preview.terms;
  const { progA,progB } = pair, { position } = next;
  const vaultA = ataOf(auth,pair.mintA,progA), vaultB = ataOf(auth,pair.mintB,progB);
  const userA = ataOf(payer,pair.mintA,progA), userB = ataOf(payer,pair.mintB,progB);
  const before = [], after = [];
  // Creation has a tight size limit. Reuse the wallet's native ATA if one
  // exists. Close only the newly created ATA, without touching an existing one.
  for (const [mint, account, send] of [[pair.mintA,userA,t.sendA],[pair.mintB,userB,t.sendB]]) {
    if (!mint.equals(WSOL) || !send) continue;
    const existing = await connection.getAccountInfo(account,"confirmed");
    if (!existing) {
      // Create (not idempotent) ensures that a concurrent ATA creation
      // fails this transaction instead of closing someone else's deposit.
      const create = createAtaIx(payer,payer,mint,TOKEN);
      create.data = Buffer.alloc(0);
      before.push(create);
      after.push(closeNative(account,payer));
    } else {
      const data = Buffer.from(existing.data);
      check(existing.owner.equals(TOKEN) && data.length === 165 && data[108] === 1 &&
        new PublicKey(data.subarray(0,32)).equals(WSOL) && new PublicKey(data.subarray(32,64)).equals(payer) &&
        data.readUInt32LE(109) === 1, "Invalid native token account");
    }
    before.push(...fundNative(payer,account,send));
  }
  const create = ix(id,[ws(payer),ws(address),ro(auth),ro(pair.mintA),ro(pair.mintB),w(vaultA),w(vaultB),
    ws(position.address),w(position.nft),w(position.nftAccount),w(userA),w(userB),ro(TOKEN),ro(progA),ro(progB)],
    createData(bump,t));
  const instructions = [
    allocate(payer,kp,POOL_SIZE,id,pRent), ...next.instructions,
    createAtaIx(payer,auth,pair.mintA,progA),createAtaIx(payer,auth,pair.mintB,progB),
    ...before,create,...after,
  ];
  // This is an address receipt. Read the funded pool before routing to it.
  const pool = { address, auth, bump, vaultA, vaultB, program:id, mintA:pair.mintA, mintB:pair.mintB };
  return { ...build(payer,instructions,[kp,...next.signers],650000,priority,true), pool,position,preview };
}

function lockInstruction(id,pool,user,position,action) {
  const { permanent=0n,cliffAmount=0n,perPeriod=0n,periods=0n,cliff=0n,frequency=0n } = action;
  const data = pack(permanent,cliffAmount,perPeriod,periods,cliff,frequency);
  const vest = cliffAmount + perPeriod * periods;
  const now = pointOf(pool), first = cliff || now;
  check(periods <= 65535n && (permanent || vest) && permanent + vest <= position.available,
    "Choose a positive lock within the available liquidity");
  if (vest) {
    check(!position.locked, "This position already has a vesting schedule");
    check(first >= now && (first > now || periods > 0n) && (!periods || (frequency && perPeriod)),
      "Choose a future cliff or a positive vesting interval and amount");
    requireU64(first + periods * frequency, "last vesting point");
  }
  return ix(id,[ws(user),w(pool.address),w(position.address),ro(position.nftAccount)],[5,...data]);
}

function adjustment(pool,previous,position,action) {
  check(position.canAdjust, "Adjustment requires the entire pool in one fully unlocked adjustable position");
  // The program accepts targets without maximum debits. Reread reserves
  // before review, then require the wallet holder to acknowledge that a
  // pending swap could change the required transfer again before execution.
  check(action.acceptVariableDebit === true, "Review the variable debit before adjusting reserves");
  check(previous.resA === pool.resA && previous.resB === pool.resB && previous.virtA === pool.virtA &&
    previous.virtB === pool.virtB, "Pool balances moved. Review the adjustment again.");
  const { reserveA, reserveB, virtualA, virtualB } = action;
  const data = [7,...pack(reserveA,reserveB,virtualA,virtualB),0,0];
  const side = (target,current,virtual,info) => {
    const send = target > current ? target - current : 0n;
    const actual = target - transferFee(send,info.fee);
    check(requireU64(actual + virtual,"effective reserve") > 0n, "Each effective reserve must be positive");
    return { send,actual };
  };
  const a = side(reserveA,pool.resA,virtualA,pool.infoA);
  const b = side(reserveB,pool.resB,virtualB,pool.infoB);
  check(a.actual || b.actual, "Keep some real liquidity in this pool");
  return { data,sendA:a.send,sendB:b.send };
}

function positionData(pool,previous,position,action) {
  if (action.type === "add") {
    const { sendA,sendB,minLiquidity } = action;
    const quote = quoteAdd(pool,sendA,sendB);
    check(requireU64(minLiquidity,"minimum liquidity") > 0n && quote.liquidity >= minLiquidity,
      "Deposit no longer meets the minimum liquidity");
    return { data:[1,...pack(sendA,sendB,minLiquidity),0,0], sendA,sendB,quote };
  }
  if (action.type === "remove") {
    const { liquidity,minA,minB } = action;
    const quote = quoteRemove(pool,liquidity);
    check(liquidity <= position.available, "Insufficient unlocked liquidity");
    const valid = (min,gross) => requireU64(min,"withdrawal minimum") <= gross && (min || !gross);
    check(valid(minA,quote.grossA) && valid(minB,quote.grossB), "Review both gross withdrawal minima");
    return { data:[2,...pack(liquidity,minA,minB),0,0], quote };
  }
  if (action.type === "claim") {
    check(position.netClaimA || position.netClaimB, "No claimable fees after transfers");
    check(position.claimA <= pool.a.owed && position.claimB <= pool.b.owed, "Claim exceeds recorded LP fees");
    return { data:[4,0,0] };
  }
  if (action.type === "adjust") return adjustment(pool,previous,position,action);
  throw Error("Unknown v2 position action");
}

export async function positionTx(connection,program,previous,user,owned,action,priority=0) {
  const id = programKey(program), payer = new PublicKey(user);
  verifyPool(id,previous);
  check(!previous.positionBlocked,previous.positionBlocked);
  if (action.type === "new") {
    const pool = await fetchPool(connection,id,previous.address);
    compareReview(previous,pool);
    usable(id,pool);
    check(!pool.positionBlocked,pool.positionBlocked);
    check(!pool.adjustable && pool.liquidity > 0n, "This pool does not accept new positions");
    const { position,signers,instructions } = await newPosition(connection,id,payer,pool.address,pool.auth);
    const create = ix(id,[ws(payer),w(pool.address),ro(pool.auth),ws(position.address),w(position.nft),
      w(position.nftAccount),ro(TOKEN)],[8]);
    return { ...build(payer,[...instructions,create],signers,300000,priority), position };
  }
  check(owned?.address && owned.nftAccount, "Choose an owned position");
  const {pool,position} = await refreshOwned(connection,id,previous,payer,owned);
  compareReview(previous,pool);
  usable(id,pool);
  check(!pool.positionBlocked,pool.positionBlocked);
  if (action.type === "lock") {
    return build(payer,[lockInstruction(id,pool,payer,position,action)],[],125000,priority);
  }
  const { data,sendA=0n,sendB=0n,quote } = positionData(pool,previous,position,action);
  const a = tokenAccounts(pool,payer,sendA,sendB);
  const instruction = ix(id,[ws(payer),w(pool.address),ro(pool.auth),w(position.address),ro(position.nftAccount),
    ro(pool.mintA),ro(pool.mintB),w(pool.vaultA),w(pool.vaultB),w(a.a),w(a.b),ro(pool.progA),ro(pool.progB)],data);
  return { ...build(payer,[...a.before,instruction,...a.after],a.signers,450000,priority), quote };
}
