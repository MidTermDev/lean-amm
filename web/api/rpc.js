// The page's way to the chain: the page asks here, and this asks the RPC node named by HELIUS_RPC_URL
// (`vercel env add HELIUS_RPC_URL production`; any mainnet RPC URL will do), whose key so never reaches
// the browser; without one, mainnet's public RPC, which refuses browsers but not servers. Only what the
// page needs is passed on: listing this program's pools, reading accounts (and a wallet's token
// accounts, for its token list), sending a transaction that calls this program and following it, at a
// rate one person at the page needs. It is not an open RPC proxy.
const UPSTREAM = process.env.HELIUS_RPC_URL || process.env.RPC_URL || "https://api.mainnet-beta.solana.com";
const PROGRAM = process.env.LEAN_AMM_PROGRAM || "AMXwyCL9aEBrbEWdMEi1ro89VCwPhNrQPdeRkGCf9n8E";
const ALLOWED = new Set([
  "getProgramAccounts", "getMultipleAccounts", "getAccountInfo", "getBalance", "getLatestBlockhash",
  "getMinimumBalanceForRentExemption", "getBlockHeight", "getSignatureStatuses", "sendTransaction",
  "getTokenAccountBalance", "getSlot", "getTokenAccountsByOwner", "getEpochInfo",
]);
const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
// lSOL's stake pool: a stake-pool program call is passed on when the transaction names this pool
const STAKE_POOL_PROGRAM = "SPoo1Ku8WFXoNDMHPsrGSTSG1Y47rzgn41SLUNakuHy";
const LSOL_POOL = process.env.LSOL_POOL || "FCYwiSDonugcEKUpMvAAuMiGhDErxG2kkLPMCkSFAYAM";
const key58 = (k) => Buffer.from([...k].reduce((n, c) => n * 58n + BigInt(B58.indexOf(c)), 0n).toString(16).padStart(64, "0"), "hex");
const STAKE_POOL_KEY = key58(STAKE_POOL_PROGRAM), LSOL_POOL_KEY = key58(LSOL_POOL);
const PROGRAM_KEY = Buffer.from([...PROGRAM].reduce((n, c) => n * 58n + BigInt(B58.indexOf(c)), 0n).toString(16).padStart(64, "0"), "hex");

/** Does this transaction (base64, legacy or v0) call the program? A program called is always among a
 * message's own keys, never a lookup table's. */
function callsProgram(base64) {
  if (typeof base64 !== "string" || base64.length > 1700) return false;
  const b = Buffer.from(base64, "base64");
  let o = 0;
  const len = () => { let n = 0, s = 0, x; do { x = b[o++]; n |= (x & 0x7f) << s; s += 7; } while (x & 0x80 && s < 21); return n; };
  const skip = (size) => { const n = len(); o += size * n; return n; }; // (not o += …: that reads o before len moves it)
  skip(64); // signatures
  if (b[o] & 0x80) o++; // a versioned message's prefix
  o += 3;
  const keys = len(), at = o;
  o += 32 * keys + 32; // the keys, the blockhash
  const named = (target) => { for (let j = 0; j < keys; j++) if (b.subarray(at + 32 * j, at + 32 * j + 32).equals(target)) return true; return false; };
  for (let i = len(); i > 0 && o < b.length; i--) {
    const k = b[o++];
    if (k < keys && b.subarray(at + 32 * k, at + 32 * k + 32).equals(PROGRAM_KEY)) return true;
    if (k < keys && b.subarray(at + 32 * k, at + 32 * k + 32).equals(STAKE_POOL_KEY) && named(LSOL_POOL_KEY)) return true;
    skip(1); skip(1); // its accounts, its data
  }
  return false;
}

/** Requests in the last minute, by address: at most 240, of which 10 transactions. (Each instance of
 * this function counts its own; a rate rule in Vercel's firewall counts them all.) */
const recent = new Map();
function tooMany(ip, sending) {
  const now = Date.now();
  let r = recent.get(ip);
  if (!r || now - r.since > 60000) {
    if (recent.size > 10000) recent.clear();
    r = { since: now, all: 0, sent: 0 };
    recent.set(ip, r);
  }
  r.all++;
  if (sending) r.sent++;
  return r.all > 240 || r.sent > 10;
}

function refuse(res, id, message) {
  res.status(200).json({ jsonrpc: "2.0", id: id ?? null, error: { code: -32601, message } });
}

export default async function handler(req, res) {
  res.setHeader("Cache-Control", "no-store");
  if (req.method !== "POST") return res.status(405).send("POST JSON-RPC here\n");
  const body = typeof req.body === "string" ? JSON.parse(req.body || "null") : req.body;
  if (!body || Array.isArray(body) || typeof body.method !== "string") return refuse(res, null, "one JSON-RPC request at a time");
  const { method, params = [], id } = body;
  if (!ALLOWED.has(method)) return refuse(res, id, `${method} is not passed on here`);
  const ip = String(req.headers["x-forwarded-for"] || req.socket?.remoteAddress || "").split(",")[0].trim();
  if (tooMany(ip, method === "sendTransaction")) return res.status(429).json({ jsonrpc: "2.0", id, error: { code: -32005, message: "too many requests: wait a minute" } });
  if (method === "sendTransaction" && !(params[1]?.encoding === "base64" && callsProgram(params[0]))) return refuse(res, id, "only transactions of this program are sent from here");
  if (method === "getProgramAccounts" && params[0] !== PROGRAM) return refuse(res, id, "only this program's accounts are listed here");
  if (method === "getMultipleAccounts" && !(Array.isArray(params[0]) && params[0].length <= 100)) return refuse(res, id, "at most 100 accounts at a time");
  if (method === "getSignatureStatuses" && !(Array.isArray(params[0]) && params[0].length <= 50)) return refuse(res, id, "at most 50 signatures at a time");
  try {
    const upstream = await fetch(UPSTREAM, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id, method, params }),
      signal: AbortSignal.timeout(15000),
    });
    res.status(upstream.status).setHeader("Content-Type", "application/json");
    res.send(Buffer.from(await upstream.arrayBuffer()));
  } catch {
    res.status(502).json({ jsonrpc: "2.0", id, error: { code: -32000, message: "the RPC node did not answer" } });
  }
}
