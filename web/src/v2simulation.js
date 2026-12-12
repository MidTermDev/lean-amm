// Direct simulation of a complete, unsigned Solana v1 launch. Request only
// the nine accounts needed to check the resulting pool and token ownership.
import { PublicKey } from "@solana/web3.js";
import { Buffer } from "buffer";
import { TOKEN, WSOL, METADATA_PROGRAM, ataOf, authority, createAtaIx, initMintIx, mintToIx, revokeMintIx } from "./amm.js";
import { inspectV1, V1_LOADED_BYTES } from "./v2wire.js";
import { V2_PROGRAM } from "./v2deployment.js";
import { LSOL, DECIMALS, LAUNCH_UNITS, quoteFingerprint, readLaunchQuote, launchTerms } from "./v2launch.js";
import { readPool, readPosition } from "./v2.js";

const invalid="Launch simulation differs from the reviewed mint, pool or position.";
const failed="The RPC could not simulate this Solana v1 launch. No launch was submitted.";
const check=(ok,reason=invalid)=>{if (!ok) throw Error(reason);};
const pub=k=>new PublicKey(k);
const key=(d,at)=>pub(d.subarray(at,at+32));
const name=k=>k.toBase58();

function bytes(row,owner) {
  check(row?.executable===false && row.owner===name(owner) && Array.isArray(row.data) &&
    row.data.length===2 && typeof row.data[0]==="string" && row.data[1]==="base64");
  const data=Buffer.from(row.data[0],"base64");
  check(data.toString("base64")===row.data[0]);
  return data;
}
function mintAccount(row,decimals,supply) {
  const data=bytes(row,TOKEN);
  check(data.length===82 && data[44]===decimals && data[45]===1 && data.readBigUInt64LE(36)===supply &&
    !data.readUInt32LE(0) && !data.readUInt32LE(46));
}
function holding(row,mint,holder,balance) {
  const data=bytes(row,TOKEN);
  check(data.length===165 && data[108]===1 && key(data,0).equals(mint) && key(data,32).equals(holder) &&
    data.readBigUInt64LE(64)===balance && !data.readUInt32LE(72) &&
    !data.readBigUInt64LE(121) && !data.readUInt32LE(129));
  if (mint.equals(WSOL)) {
    const rent=data.readBigUInt64LE(113);
    check(data.readUInt32LE(109)===1 && rent>0n && Number.isSafeInteger(row.lamports) && BigInt(row.lamports)===rent+balance);
  } else check(data.readUInt32LE(109)===0);
}
function matches(ix, expected) {
  check(ix.programId.equals(expected.programId) && ix.data.equals(expected.data) &&
    ix.keys.length===expected.keys.length && ix.keys.every((k,i)=>k.pubkey.equals(expected.keys[i].pubkey)));
}
function metadata(row,mint,user,ix) {
  const raw=bytes(row,METADATA_PROGRAM);
  check(raw[0]===4 && key(raw,1).equals(user) && key(raw,33).equals(mint));
  // Metaplex pads its Borsh strings with zero bytes on chain.
  const field=(d,at,limit)=>{
    check(at+4<=d.length);
    const size=d.readUInt32LE(at);
    check(size>0 && size<=limit && at+4+size<=d.length);
    return d.subarray(at+4,at+4+size);
  };
  let a=65,b=1;
  for (const limit of [32,10,200]) {
    const actual=field(raw,a,limit), expected=field(ix.data,b,limit);
    check(actual.subarray(0,expected.length).equals(expected) && !actual.subarray(expected.length).some(Boolean));
    a+=4+actual.length;
    b+=4+expected.length;
  }
  // No seller fee, creators or primary sale, and the record is immutable.
  check(a+5<=raw.length && !raw.subarray(a,a+5).some(Boolean));
}

export async function verifyLaunchSimulation(connection,built,user) {
  const {pool,position,mint,preview,lock}=built, payer=pub(user);
  const quote=built.quote ?? pool.mintB ?? LSOL;
  const expected=built.quoteInfo ? quoteFingerprint(built.quoteInfo) : null;
  check((expected && built.quoteInfo.mint.equals(quote)) || (!expected && quote.equals(LSOL)));
  const t=launchTerms(preview.terms.virtualB,preview.terms.cliff,preview.terms.virtualA,
    preview.terms.sendA,preview.terms);
  const supply=t.sendA;
  check(typeof lock==="boolean" && preview.terms.sendB===0n && preview.terms.mode===1 && preview.terms.byTime===true &&
    (preview.reserveA==null || preview.reserveA===supply) && (preview.reserveB==null || preview.reserveB===0n) &&
    (built.supply==null || built.supply===supply) && (built.virtualA==null || built.virtualA===t.virtualA) &&
    (!pool.mintA || pool.mintA.equals(mint)) && (!pool.mintB || pool.mintB.equals(quote)));
  const program=pub(V2_PROGRAM), wire=Uint8Array.from(built.wire);
  const packet=inspectV1(wire), {instructions,signerKeys}=packet;
  const [auth,bump]=authority(program,pool.address);
  const [meta]=PublicKey.findProgramAddressSync(
    [Buffer.from("metadata"),METADATA_PROGRAM.toBuffer(),mint.toBuffer()],METADATA_PROGRAM);
  const creatorAta=ataOf(payer,mint,TOKEN);
  check(program.equals(pool.program) && pool.auth.equals(auth) && signerKeys.length===4 &&
    signerKeys[0].equals(payer) && [mint,pool.address,position.address].every(k=>signerKeys.some(s=>s.equals(k))) &&
    packet.signatures.every(s=>!s.some(Boolean)) && packet.blockhash===name(PublicKey.default) &&
    packet.computeUnitLimit===LAUNCH_UNITS && packet.loadedAccountsDataSizeLimit===V1_LOADED_BYTES &&
    instructions.length===(lock ? 16 : 15) && instructions[2].programId.equals(METADATA_PROGRAM) &&
    instructions[2].data[0]===33 && instructions[2].keys[0].pubkey.equals(meta) &&
    instructions[14].programId.equals(program) && instructions[14].data[0]===0);
  check(pool.vaultA.equals(ataOf(auth,mint,TOKEN)) && pool.vaultB.equals(ataOf(auth,quote,TOKEN)) &&
    position.nftAccount.equals(ataOf(payer,position.nft,TOKEN)));
  matches(instructions[1],initMintIx(mint,DECIMALS,payer));
  matches(instructions[3],createAtaIx(payer,payer,mint,TOKEN));
  matches(instructions[4],createAtaIx(payer,payer,quote,TOKEN));
  matches(instructions[5],mintToIx(mint,creatorAta,payer,supply));
  matches(instructions[6],revokeMintIx(mint,payer));
  matches(instructions[12],createAtaIx(payer,auth,mint,TOKEN));
  matches(instructions[13],createAtaIx(payer,auth,quote,TOKEN));
  const data=Buffer.alloc(96);
  data.set([0,bump,2,1,t.schedule]);
  [t.cliff,t.periods,t.frequency,t.reduction,t.activation,t.virtualA,t.virtualB,supply]
    .forEach((value,i)=>data.writeBigUInt64LE(value,8+i*8));
  const accounts=[payer,pool.address,auth,mint,quote,pool.vaultA,pool.vaultB,position.address,
    position.nft,position.nftAccount,creatorAta,ataOf(payer,quote,TOKEN),TOKEN,TOKEN,TOKEN];
  check(instructions[14].data.equals(data) && instructions[14].keys.length===accounts.length &&
    instructions[14].keys.every((k,i)=>k.pubkey.equals(accounts[i])));
  if (lock) {
    const locked=Buffer.alloc(49), owners=[payer,pool.address,position.address,position.nftAccount];
    locked[0]=5; locked.writeBigUInt64LE(preview.liquidity,1);
    check(instructions[15].programId.equals(program) && instructions[15].data.equals(locked) &&
      instructions[15].keys.length===4 && instructions[15].keys.every((k,i)=>k.pubkey.equals(owners[i])));
  }
  const addresses=[mint,pool.address,pool.vaultA,pool.vaultB,position.address,position.nft,
    position.nftAccount,creatorAta,meta].map(name);
  let response;
  try {
    // web3.js serializes a versioned envelope through serialize(). Its built-in
    // VersionedTransaction currently only encodes the older transaction types.
    response=await connection.simulateTransaction({message:packet.message,serialize:()=>wire},{
      commitment:"confirmed",sigVerify:false,replaceRecentBlockhash:true,
      accounts:{encoding:"base64",addresses},
    });
  } catch { throw Error(failed); }
  const slot=response?.context?.slot, value=response?.value;
  check(value?.err===null && Number.isSafeInteger(slot) && slot>=0 && Array.isArray(value.accounts) &&
    value.accounts.length===addresses.length && Number.isSafeInteger(value.unitsConsumed) &&
    value.unitsConsumed>0 && value.unitsConsumed<=LAUNCH_UNITS,failed);
  const [issued,state,vaultA,vaultB,record,nft,nftAccount,creator,metadataAccount]=value.accounts;
  const poolState=readPool(bytes(state,program),pub);
  const pos=readPosition(bytes(record,program),pub);
  const liquidity=preview.liquidity, locked=lock ? liquidity : 0n;
  // Re-read the quote's authority settings after simulation. The original
  // lSOL wire fixture predates quote receipts and has only the pinned mint.
  const current=expected ? await readLaunchQuote(connection,quote,expected) : null;
  check(poolState.auth.equals(auth) && poolState.bump===bump && poolState.creator.equals(payer) &&
    poolState.a.mint.equals(mint) && poolState.b.mint.equals(quote) &&
    poolState.a.vault.equals(pool.vaultA) && poolState.b.vault.equals(pool.vaultB) &&
    poolState.a.decimals===DECIMALS && poolState.b.decimals===(current?.decimals ?? 9) &&
    poolState.a.flags===0 && poolState.b.flags===(current?.flags ?? 0) &&
    poolState.b.authorities.freeze?.toBase58()===current?.authorities.freeze?.toBase58() &&
    poolState.a.reserve===supply && !poolState.b.reserve && poolState.a.virtual===t.virtualA &&
    poolState.b.virtual===t.virtualB && !poolState.adjustable && poolState.byTime &&
    poolState.cliff===t.cliff && !poolState.compound && poolState.mode===1 &&
    !poolState.dynamic && poolState.schedule===t.schedule && poolState.periods===t.periods &&
    poolState.frequency===t.frequency && poolState.reduction===t.reduction &&
    (!t.activation || poolState.activation===t.activation) && poolState.positions===1n &&
    poolState.liquidity===liquidity && liquidity>0n && poolState.permanent===locked &&
    !poolState.a.owed && !poolState.b.owed && !poolState.a.protocol && !poolState.b.protocol &&
    !poolState.accA && !poolState.accB);
  check(pos.pool.equals(pool.address) && pos.nft.equals(position.nft) && pos.permanent===locked &&
    pos.unlocked===liquidity-locked && !pos.vesting && !pos.pendingA && !pos.pendingB &&
    !pos.checkpointA && !pos.checkpointB);
  mintAccount(issued,DECIMALS,supply);
  mintAccount(nft,0,1n);
  holding(vaultA,mint,auth,supply);
  holding(vaultB,quote,auth,0n);
  holding(creator,mint,payer,0n);
  holding(nftAccount,position.nft,payer,1n);
  metadata(metadataAccount,mint,payer,instructions[2]);
  check(Buffer.from(wire).equals(Buffer.from(built.wire)));
  return {slot,units:value.unitsConsumed,liquidity,locked,supply};
}
