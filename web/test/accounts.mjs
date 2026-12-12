import { PublicKey } from "@solana/web3.js";
import * as amm from "../src/amm.js";

const address = n => new PublicKey(Uint8Array.from({ length:32 }, (_,i) => (n * 17 + i) % 256));
const owner = address(1), program = address(2);
function examplePool(index, mintA, mintB) {
  const addressKey = address(index);
  const [auth,bump] = amm.authority(program,addressKey);
  return {
    address: addressKey, mintA, mintB, auth, bump,
    vaultA:address(index+1), vaultB:address(index+2), lpMint:address(index+3),
    resA:1_000_000_000n, resB:4_000_000_000n, virtA:0n,virtB:0n, shares:2_000_000_000n,
    fee:30, decA:6,decB:6,progA:amm.TOKEN,progB:amm.TOKEN
  };
}
function serialize(p) {
  const data = Buffer.alloc(256); amm.MAGIC.copy(data);
  data.set([p.bump,p.decA,p.decB],8); data.writeUInt16LE(p.fee,12);
  [p.mintA,p.mintB,p.vaultA,p.vaultB,p.lpMint,p.auth].forEach((k,i) => data.set(k.toBytes(),16+i*32));
  [p.resA,p.resB,p.shares,p.virtA,p.virtB].forEach((n,i) => data.writeBigUInt64LE(n,208+i*8));
  const token = size => ({ owner:amm.TOKEN, data:Buffer.alloc(size), executable:false });
  const mint = () => { const m = token(82); m.data.set([6,1],44); return m; };
  const vault = (m,n) => {
    const v = token(165);
    v.data.set(m.toBytes()); v.data.set(p.auth.toBytes(),32); v.data.writeBigUInt64LE(n,64);
    v.data[108] = 1; return v;
  };
  return [{owner:program,data,executable:false},mint(),mint(),vault(p.mintA,p.resA),vault(p.mintB,p.resB)];
}
export { address, program, owner, examplePool, serialize };
