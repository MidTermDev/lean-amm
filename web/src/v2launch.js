// Standard launch uses one Solana v1 transaction. Legacy-only wallets can
// explicitly choose two approvals. The compatibility path never splits supply
// issuance, authority removal, the deposit or an optional permanent lock.
import { Buffer } from "buffer";
import {
  ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction,
} from "@solana/web3.js";
import {
  TOKEN, ataOf, createAtaIx, createMetadataIx, initMintIx, mintToIx, revokeMintIx,
} from "./amm.js";
import { buildV1 } from "./v2wire.js";
import { openLaunchPoolTx, inspectPair, previewOpen, validateLaunchTerms } from "./v2client.js";
import { LSOL, DEFAULT_LAUNCH_SUPPLY, inspectLaunchPair, quoteFingerprint, validateLaunchQuote } from "./v2accounts.js";
import { U64 } from "./v2.js";

export { LSOL, WSOL, USDC, USDT, readLaunchQuote, quoteFingerprint } from "./v2accounts.js";
export const DECIMALS = 6, SUPPLY = DEFAULT_LAUNCH_SUPPLY;
const check = (test,message) => { if (!test) throw Error(message); };
const reviewed = value => value == null ? null : typeof value === "string" ? value : quoteFingerprint(value);

function launchConfig(params) {
  const { quote = LSOL, virtualA = 0n, supply = SUPPLY } = params;
  check(quote instanceof PublicKey || typeof quote === "string", "Choose a quote mint.");
  check(typeof supply === "bigint" && supply > 0n && typeof virtualA === "bigint" && virtualA >= 0n &&
    supply + virtualA <= U64, "Check the token supply and virtual base reserve.");
  return { quote: new PublicKey(quote), virtualA, supply, expectedQuote: reviewed(params.expectedQuote) };
}

export function textField(value, limit, field) {
  check(typeof value === "string" && value.trim() && !/[\x00-\x1f\x7f]/.test(value) &&
    Buffer.byteLength(value,"utf8") <= limit, field + " must fit in " + limit + " UTF-8 bytes.");
  return value;
}
function wireBytes(tx,payer) {
  const probe = new Transaction({feePayer:payer,recentBlockhash:PublicKey.default.toBase58()}).add(...tx.instructions);
  const message = probe.compileMessage();
  return message.serialize().length + 1 + 64 * message.header.numRequiredSignatures;
}

export async function launchMintTx(connection, payer, params, priority = 0) {
  const {name,symbol,uri,virtualB,cliff} = params;
  const {quote,virtualA,supply,expectedQuote} = launchConfig(params);
  check(!quote.equals(payer), "The quote must differ from the payer.");
  const terms = virtualB !== undefined ? launchTerms(virtualB,cliff,virtualA,supply,params) : null;
  textField(name,32,"Name"); textField(symbol,10,"Ticker"); textField(uri,200,"Metadata URI");
  check(/^https:\/\/[^\s]+$/.test(uri), "The metadata service returned an unexpected URI.");
  check(Number.isSafeInteger(priority) && priority >= 0, "Invalid priority fee");
  const lamports = await connection.getMinimumBalanceForRentExemption(82,"confirmed");
  check(Number.isSafeInteger(lamports) && lamports > 0, "Unable to read mint rent.");
  const signer = Keypair.generate(), mint = signer.publicKey;
  // A metadata-only call without launch terms retains the original lSOL
  // setup API. Every configured launch checks the quote before this approval.
  const pair = terms || params.quote !== undefined || params.supply !== undefined || params.virtualA !== undefined || expectedQuote !== null ?
    await inspectLaunchPair(connection,mint,quote,supply,expectedQuote) : null;
  if (terms) previewOpen(pair,terms);
  const tx = new Transaction({feePayer:payer}).add(ComputeBudgetProgram.setComputeUnitLimit({units:300000}));
  if (priority) tx.add(ComputeBudgetProgram.setComputeUnitPrice({microLamports:priority}));
  tx.add(
    SystemProgram.createAccount({fromPubkey:payer,newAccountPubkey:mint,space:82,lamports,programId:TOKEN}),
    initMintIx(mint,DECIMALS,payer),
    createMetadataIx(mint,payer,payer,{name,symbol,uri}),
    createAtaIx(payer,payer,mint,TOKEN),
    createAtaIx(payer,payer,quote,TOKEN)
  );
  const size = wireBytes(tx,payer);
  check(size <= 1232,"Metadata exceeds the transaction size limit.");
  return {tx,signers:[signer],mint,size,quote,supply,virtualA,quoteInfo:pair?.infoB ?? null};
}

export async function checkLaunchMint(connection,payer,mint,quote=LSOL,expectedQuote=null) {
  const b = new PublicKey(quote), expected = reviewed(expectedQuote);
  check(!b.equals(mint) && !b.equals(payer), "Choose a different quote mint.");
  const account = ataOf(payer,mint,TOKEN);
  const [m,a] = await connection.getMultipleAccountsInfo([mint,account],"confirmed");
  check(m?.owner.equals(TOKEN) && !m.executable && m.data.length === 82 && m.data[45] === 1 &&
    m.data[44] === DECIMALS && m.data.readUInt32LE(0) === 1 && m.data.readUInt32LE(46) === 0 &&
    new PublicKey(m.data.subarray(4,36)).equals(payer) && m.data.readBigUInt64LE(36) === 0n,
    "Use your original empty mint. If it has a supply, check for an existing pool before retrying.");
  check(a?.owner.equals(TOKEN) && !a.executable && a.data.length === 165 && a.data[108] === 1 &&
    new PublicKey(a.data.subarray(0,32)).equals(mint) && new PublicKey(a.data.subarray(32,64)).equals(payer) &&
    a.data.readBigUInt64LE(64) === 0n && a.data.readUInt32LE(72) === 0 &&
    a.data.readUInt32LE(109) === 0 && !a.data.readBigUInt64LE(121) && a.data.readUInt32LE(129) === 0,
    "The new token account must be empty and have no delegate or close authority.");
  const pair = await inspectPair(connection,mint,b);
  check(pair.progA.equals(TOKEN) && pair.decA === DECIMALS && pair.infoA.supply === 0n &&
    pair.infoA.mintAuthority?.equals(payer) && !pair.infoA.authorities.freeze,
    "The empty mint changed. Verify the original mint and try again.");
  validateLaunchQuote(pair.infoB,expected);
  return pair;
}

export function launchTerms(virtualB,cliff,virtualA=0n,supply=SUPPLY,options={}) {
  const { activation=0n,schedule=0,frequency=0n,periods=0n,reduction=0n } = options;
  check(!options.dynamic && !options.compound && !options.adjustable, "Launches use fixed ranges without dynamic fees or compounding.");
  return validateLaunchTerms({sendA:supply,sendB:0n,virtualA,virtualB,cliff,byTime:true,adjustable:false,mode:1,
    activation,schedule,frequency,periods,reduction});
}
export async function launchPoolTx(connection,program,payer,params,priority=0,reviewedPair=null) {
  const {mint,virtualB,cliff,lock} = params;
  const {quote,virtualA,supply,expectedQuote} = launchConfig(params);
  check(typeof lock === "boolean","Choose whether to lock liquidity.");
  const terms = launchTerms(virtualB,cliff,virtualA,supply,params);
  const pair = await checkLaunchMint(connection,payer,mint,quote,expectedQuote);
  const built = await openLaunchPoolTx(connection,program,payer,mint,quote,terms,quoteFingerprint(pair.infoB),
    { priority, reviewedPair: reviewedPair || pair });
  const at = built.tx.instructions.findIndex(ix => !ix.programId.equals(ComputeBudgetProgram.programId));
  built.tx.instructions.splice(at,0,
    mintToIx(mint,ataOf(payer,mint,TOKEN),payer,supply),revokeMintIx(mint,payer));
  if (lock) {
    lockWholePosition(program,payer,built);
    // Two v2 instructions plus setup use the default per-instruction compute
    // budget. Omitting the limit instruction and its program key keeps this
    // atomic packet under 1,232 bytes. Never discard a chosen priority price.
    if (!priority) built.tx.instructions = built.tx.instructions.filter(ix=>!ix.programId.equals(ComputeBudgetProgram.programId));
  }
  built.size=wireBytes(built.tx,payer);
  check(built.size<=1232,priority?"Launch exceeds the packet limit. Review with zero priority fee.":"Launch exceeds the transaction size limit.");
  return { ...built, mint, lock, quote, supply, virtualA, quoteInfo:validateLaunchQuote(pair.infoB,expectedQuote) };
}

function lockWholePosition(program,payer,built) {
  const data=Buffer.alloc(49);
  data[0]=5; data.writeBigUInt64LE(built.preview.liquidity,1);
  const keys = [payer,built.pool.address,built.position.address,built.position.nftAccount]
    .map((pubkey,index)=>({pubkey,isSigner:index===0,isWritable:index!==3}));
  built.tx.add(new TransactionInstruction({programId:program,keys,data}));
}

export const LAUNCH_UNITS = 600000;
export async function atomicLaunchTx(connection, program, payer, params, priority=0) {
  const {virtualB,cliff,lock} = params;
  const {quote,virtualA,supply,expectedQuote}=launchConfig(params);
  check(typeof lock === "boolean","Choose whether to lock liquidity.");
  const terms=launchTerms(virtualB,cliff,virtualA,supply,params);
  const setup=await launchMintTx(connection,payer,{...params,quote,supply,virtualA,expectedQuote});
  const {mint,quoteInfo}=setup;
  const built=await openLaunchPoolTx(connection,program,payer,mint,quote,terms,quoteFingerprint(quoteInfo));
  if (lock) lockWholePosition(program,payer,built);
  // V1 carries the total priority price and CU limit in the header.
  const instructions=[
    ...setup.tx.instructions,
    mintToIx(mint,ataOf(payer,mint,TOKEN),payer,supply),
    revokeMintIx(mint,payer),
    ...built.tx.instructions,
  ].filter(ix=>!ix.programId.equals(ComputeBudgetProgram.programId));
  const wire=buildV1(payer,instructions,priority,LAUNCH_UNITS);
  check(wire.length<=4096,"This launch exceeds the Solana v1 size limit.");
  return {wire,size:wire.length,signers:[...setup.signers,...built.signers],mint,lock,quote,supply,virtualA,quoteInfo,
    pool:built.pool,position:built.position,preview:built.preview};
}
