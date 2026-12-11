// node scripts/keys-v2.mjs: writes LeanAmmV2/Keys.lean, the protocol fee destinations the builds pin, as the four
// little-endian words lean-svm compares, and tests-v2/keys.json.
import { writeFileSync } from 'node:fs';

// The fee destination: the owner of the token accounts ClaimProtocol pays (a wallet or a multisig vault the owner
// controls). The mainnet one is not set yet: left null it is a placeholder, which `make v2-mainnet` refuses to build.
const MAINNET = null;
// devnet: the devnet deployer wallet (devnet SOL only)
const DEVNET = 'GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8';
// LiteSVM tests only
const TEST = 'Fee1111111111111111111111111111111111111111';

const A = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
function b58(s) {
  let n = 0n; for (const c of s) { const i = A.indexOf(c); if (i < 0) throw new Error(s); n = n * 58n + BigInt(i); }
  const out = []; while (n > 0n) { out.unshift(Number(n & 255n)); n >>= 8n; }
  for (const c of s) { if (c === '1') out.unshift(0); else break; }
  if (out.length !== 32) throw new Error(`${s}: ${out.length} bytes`); return Buffer.from(out);
}
const enc = (b) => { let n = 0n; for (const x of b) n = n * 256n + BigInt(x); let s = ''; while (n > 0n) { s = A[Number(n % 58n)] + s; n /= 58n; } for (const x of b) { if (x === 0) s = '1' + s; else break; } return s; };
const placeholder = Buffer.from('lean-amm-v2 fee PLACEHOLDER'.padEnd(32));
const K = {
  feeMain: [MAINNET ?? placeholder, `the protocol fee destination, mainnet${MAINNET ? '' : ' (PLACEHOLDER)'}`],
  feeDev: [DEVNET, 'the protocol fee destination, devnet (the devnet deployer wallet)'],
  feeTest: [TEST, 'the protocol fee destination of the LiteSVM test build'],
};
let out = `/-! The protocol fee destinations the builds pin, as the four little-endian words a key is compared by (written
by \`node scripts/keys-v2.mjs\`; do not edit). -/

namespace LeanAmmV2.Keys

`;
const json = {};
for (const [name, [v, c]] of Object.entries(K)) {
  const b = typeof v === 'string' ? b58(v) : v;
  const w = [0, 8, 16, 24].map((o) => '0x' + b.readBigUInt64LE(o).toString(16).padStart(16, '0'));
  out += `/-- ${c}: \`${enc(b)}\` -/\n${w.map((x, i) => `abbrev ${name}${i} : UInt64 := ${x}`).join('\n')}\n`;
  json[name] = enc(b);
}
out += '\nend LeanAmmV2.Keys\n';
writeFileSync(new URL('../LeanAmmV2/Keys.lean', import.meta.url), out);
writeFileSync(new URL('../tests-v2/keys.json', import.meta.url), JSON.stringify(json, null, 1) + '\n');
console.log(json);
