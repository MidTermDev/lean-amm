// Lean AMM's backend: what the market page asks a server for, so that a visitor's browser does as little
// as possible and never holds an RPC key.
//
//   POST /rpc            a JSON-RPC relay to the RPC node named by HELIUS_RPC_URL (else mainnet's public
//                        RPC), passing on only what the page needs: listing this program's pools, reading
//                        accounts, sending a transaction that calls this program and following it
//   GET  /pools          every pool of the program, with its tokens (names, icons, decimals, USD prices,
//                        whether Jupiter verifies them), reserves and depth, refreshed every 10 s
//   GET  /tokens?q=...   Jupiter's token search, cached for a minute
//   GET  /health         ok
//
// No dependencies: Node 20's http and fetch.

import http from "node:http";

const PORT = Number(process.env.PORT || 8080);
const UPSTREAM = process.env.HELIUS_RPC_URL || process.env.RPC_URL || "https://api.mainnet-beta.solana.com";
const PROGRAM = process.env.LEAN_AMM_PROGRAM || "AMXwyCL9aEBrbEWdMEi1ro89VCwPhNrQPdeRkGCf9n8E";
const ORIGINS = (process.env.ALLOWED_ORIGINS || "https://amm.leanclient.app").split(",");
const JUP = "https://lite-api.jup.ag";
const SOL = "So11111111111111111111111111111111111111112";
const TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const TOKEN_2022 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";
const TRUSTED = {
  [SOL]: "SOL", EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v: "USDC", Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB: "USDT",
  B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111: "LEAN", JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN: "JUP",
  DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263: "BONK", J1toso1uCk3RLmjorhTtrVwY9HJ7X8V9yYac6Y7kGCPn: "JitoSOL",
  mSoLzYCxHdYgdzU16g5QSh3i5K3z3KZK7ytfqcJm7So: "mSOL", "2b1kV6DkPAnxd5ixfnxCpjxmKwqjjaYmCZfHsFu24GXo": "PYUSD",
};

// ------------------------------------------------------------------ base58 and the program's key

const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const decode58 = (s) => Buffer.from([...s].reduce((n, c) => n * 58n + BigInt(B58.indexOf(c)), 0n).toString(16).padStart(64, "0"), "hex");
function encode58(b) {
  let n = BigInt("0x" + (Buffer.from(b).toString("hex") || "0")), s = "";
  while (n > 0n) { s = B58[Number(n % 58n)] + s; n /= 58n; }
  for (const x of b) { if (x !== 0) break; s = "1" + s; }
  return s;
}
const PROGRAM_KEY = decode58(PROGRAM);

// ------------------------------------------------------------------ the RPC relay

const ALLOWED = new Set([
  "getProgramAccounts", "getMultipleAccounts", "getAccountInfo", "getBalance", "getLatestBlockhash",
  "getMinimumBalanceForRentExemption", "getBlockHeight", "getSignatureStatuses", "sendTransaction",
  "getTokenAccountBalance", "getSlot", "getTokenAccountsByOwner",
]);

/** Does this transaction (base64, legacy or v0) call the program? A program called is always among a
 * message's own keys, never a lookup table's. */
function callsProgram(base64) {
  if (typeof base64 !== "string" || base64.length > 1700) return false;
  const b = Buffer.from(base64, "base64");
  let o = 0;
  const len = () => { let n = 0, s = 0, x; do { x = b[o++]; n |= (x & 0x7f) << s; s += 7; } while (x & 0x80 && s < 21); return n; };
  const skip = (size) => { const n = len(); o += size * n; return n; };
  skip(64);
  if (b[o] & 0x80) o++;
  o += 3;
  const keys = len(), at = o;
  o += 32 * keys + 32;
  for (let i = len(); i > 0 && o < b.length; i--) {
    const k = b[o++];
    if (k < keys && b.subarray(at + 32 * k, at + 32 * k + 32).equals(PROGRAM_KEY)) return true;
    skip(1); skip(1);
  }
  return false;
}

/** Requests in the last minute, by address: at most 300, of which 12 transactions. */
const recent = new Map();
function tooMany(ip, sending) {
  const now = Date.now();
  let r = recent.get(ip);
  if (!r || now - r.since > 60000) {
    if (recent.size > 20000) recent.clear();
    r = { since: now, all: 0, sent: 0 };
    recent.set(ip, r);
  }
  r.all++;
  if (sending) r.sent++;
  return r.all > 300 || r.sent > 12;
}

async function upstream(method, params, id = 1) {
  const r = await fetch(UPSTREAM, {
    method: "POST", headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id, method, params }), signal: AbortSignal.timeout(15000),
  });
  return { status: r.status, body: Buffer.from(await r.arrayBuffer()) };
}

async function rpc(req, body, ip) {
  const fail = (id, message, code = -32601) => ({ status: 200, json: { jsonrpc: "2.0", id: id ?? null, error: { code, message } } });
  if (!body || Array.isArray(body) || typeof body.method !== "string") return fail(null, "one JSON-RPC request at a time");
  const { method, params = [], id } = body;
  if (!ALLOWED.has(method)) return fail(id, `${method} is not passed on here`);
  if (tooMany(ip, method === "sendTransaction")) return { status: 429, json: { jsonrpc: "2.0", id, error: { code: -32005, message: "too many requests: wait a minute" } } };
  if (method === "sendTransaction" && !(params[1]?.encoding === "base64" && callsProgram(params[0]))) return fail(id, "only transactions of this program are sent from here");
  if (method === "getProgramAccounts" && params[0] !== PROGRAM) return fail(id, "only this program's accounts are listed here");
  if (method === "getMultipleAccounts" && !(Array.isArray(params[0]) && params[0].length <= 100)) return fail(id, "at most 100 accounts at a time");
  if (method === "getSignatureStatuses" && !(Array.isArray(params[0]) && params[0].length <= 50)) return fail(id, "at most 50 signatures at a time");
  try {
    const r = await upstream(method, params, id);
    return { status: r.status, raw: r.body };
  } catch {
    return { status: 502, json: { jsonrpc: "2.0", id, error: { code: -32000, message: "the RPC node did not answer" } } };
  }
}

// ------------------------------------------------------------------ tokens (Jupiter), cached

const tokenCache = new Map(); // mint → { info, at }
const searchCache = new Map(); // query → { list, at }

async function jup(path) {
  const r = await fetch(JUP + path, { signal: AbortSignal.timeout(8000) });
  if (!r.ok) throw new Error(`jupiter ${r.status}`);
  return r.json();
}
const fromJupiter = (t) => ({
  mint: t.id, symbol: TRUSTED[t.id] || t.symbol || "", name: t.name || "", icon: t.icon || "", decimals: t.decimals,
  verified: !!t.isVerified || !!TRUSTED[t.id], trusted: !!TRUSTED[t.id], tokenProgram: t.tokenProgram || TOKEN,
  freezable: !!t.freezeAuthority, usd: typeof t.usdPrice === "number" ? t.usdPrice : null, liquidity: t.liquidity || 0,
  organic: t.organicScoreLabel || "",
});

/** What Jupiter knows of these mints, at most a minute old (unlisted ones: null, asked again after 10 min). */
async function tokenInfo(mints) {
  const now = Date.now();
  const want = [...new Set(mints)].filter((m) => { const c = tokenCache.get(m); return !c || now - c.at > (c.info ? 60000 : 600000); });
  for (let i = 0; i < want.length; i += 100) {
    const part = want.slice(i, i + 100);
    try {
      const found = await jup(`/tokens/v2/search?query=${part.join(",")}`);
      for (const t of found) tokenCache.set(t.id, { info: fromJupiter(t), at: now });
      for (const m of part) if (!found.some((t) => t.id === m)) tokenCache.set(m, { info: tokenCache.get(m)?.info || null, at: now });
    } catch { /* stale names are better than none */ }
  }
  return Object.fromEntries(mints.map((m) => [m, tokenCache.get(m)?.info || null]));
}

async function search(q) {
  q = String(q || "").trim().slice(0, 100);
  if (!q) return [];
  const c = searchCache.get(q);
  if (c && Date.now() - c.at < 60000) return c.list;
  const list = (await jup(`/tokens/v2/search?query=${encodeURIComponent(q)}`)).map(fromJupiter)
    .sort((a, b) => Number(b.trusted) - Number(a.trusted) || Number(b.verified) - Number(a.verified) || b.liquidity - a.liquidity)
    .slice(0, 50);
  for (const t of list) tokenCache.set(t.mint, { info: t, at: Date.now() });
  if (searchCache.size > 2000) searchCache.clear();
  searchCache.set(q, { list, at: Date.now() });
  return list;
}

// ------------------------------------------------------------------ the pools, cached

const POOL_SIZE = 256;
let pools = { at: 0, body: null, refreshing: null };

function parsePool(address, b) {
  if (b.length !== POOL_SIZE || b.subarray(0, 8).toString() !== "LEANAMM1") return null;
  const key = (o) => encode58(b.subarray(o, o + 32));
  return {
    address, fee: b.readUInt16LE(12), decA: b[9], decB: b[10], mintA: key(16), mintB: key(48), vaultA: key(80), vaultB: key(112),
    lpMint: key(144), auth: key(176), resA: b.readBigUInt64LE(208).toString(), resB: b.readBigUInt64LE(216).toString(),
    shares: b.readBigUInt64LE(224).toString(), bump: b[8],
  };
}

async function loadPools() {
  const r = await upstream("getProgramAccounts", [PROGRAM, { encoding: "base64", filters: [{ dataSize: POOL_SIZE }, { memcmp: { offset: 0, bytes: "DkvLjahoKdr" } }] }]);
  const j = JSON.parse(r.body.toString());
  if (j.error) throw new Error(j.error.message);
  const list = j.result.map((a) => parsePool(a.pubkey, Buffer.from(a.account.data[0], "base64"))).filter(Boolean);
  const mints = [...new Set(list.flatMap((p) => [p.mintA, p.mintB]))];
  // each mint's token program, from the chain
  const owners = {};
  for (let i = 0; i < mints.length; i += 100) {
    const part = mints.slice(i, i + 100);
    const m = JSON.parse((await upstream("getMultipleAccounts", [part, { encoding: "base64", dataSlice: { offset: 0, length: 0 } }])).body.toString());
    (m.result?.value || []).forEach((acc, k) => { owners[part[k]] = acc?.owner || TOKEN; });
  }
  const info = await tokenInfo(mints);
  const usd = (mint, units, dec) => { const t = info[mint]; return t?.verified && t.usd ? (Number(units) / 10 ** dec) * t.usd : 0; };
  const out = list.map((p) => ({
    ...p, progA: owners[p.mintA] || TOKEN, progB: owners[p.mintB] || TOKEN,
    tvl: usd(p.mintA, p.resA, p.decA) + usd(p.mintB, p.resB, p.decB),
  })).sort((a, b) => b.tvl - a.tvl);
  const tokens = Object.fromEntries(mints.map((m) => [m, info[m]]));
  return JSON.stringify({ program: PROGRAM, updated: Date.now(), pools: out, tokens });
}

async function poolsBody() {
  if (pools.body && Date.now() - pools.at < 10000) return pools.body;
  if (!pools.refreshing) {
    pools.refreshing = loadPools().then((body) => { pools = { at: Date.now(), body, refreshing: null }; return body; })
      .catch((e) => { pools.refreshing = null; if (pools.body) return pools.body; throw e; });
  }
  // a stale answer at once if there is one; the refresh lands for the next visitor
  return pools.body && Date.now() - pools.at < 120000 ? pools.body : pools.refreshing;
}

// ------------------------------------------------------------------ the server

function cors(req, res) {
  const o = req.headers.origin;
  if (o && (ORIGINS.includes(o) || /^https:\/\/lean-amm[-a-z0-9]*\.vercel\.app$/.test(o) || /^http:\/\/(localhost|127\.0\.0\.1):\d+$/.test(o))) {
    res.setHeader("Access-Control-Allow-Origin", o);
    res.setHeader("Vary", "Origin");
    res.setHeader("Access-Control-Allow-Methods", "GET, POST, OPTIONS");
    res.setHeader("Access-Control-Allow-Headers", "Content-Type, solana-client");
    res.setHeader("Access-Control-Max-Age", "86400");
  }
}
function send(res, status, body, type = "application/json", cache = "no-store") {
  res.writeHead(status, { "Content-Type": type, "Cache-Control": cache, "X-Content-Type-Options": "nosniff" });
  res.end(typeof body === "string" || Buffer.isBuffer(body) ? body : JSON.stringify(body));
}

const server = http.createServer(async (req, res) => {
  cors(req, res);
  if (req.method === "OPTIONS") return send(res, 204, "");
  const url = new URL(req.url, "http://x");
  const ip = String(req.headers["x-forwarded-for"] || req.socket.remoteAddress || "").split(",")[0].trim();
  try {
    if (url.pathname === "/health") return send(res, 200, { ok: true, program: PROGRAM, upstream: UPSTREAM.includes("helius") ? "helius" : "public" });
    if (url.pathname === "/pools" && req.method === "GET") return send(res, 200, await poolsBody(), "application/json", "public, max-age=5");
    if (url.pathname === "/tokens" && req.method === "GET") {
      if (tooMany(ip, false)) return send(res, 429, { error: "too many requests" });
      return send(res, 200, await search(url.searchParams.get("q")), "application/json", "public, max-age=60");
    }
    if (url.pathname === "/token-info" && req.method === "GET") {
      const mints = String(url.searchParams.get("mints") || "").split(",").filter((m) => /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(m)).slice(0, 100);
      return send(res, 200, await tokenInfo(mints), "application/json", "public, max-age=30");
    }
    if (url.pathname === "/rpc" && req.method === "POST") {
      let raw = "";
      for await (const chunk of req) { raw += chunk; if (raw.length > 20000) return send(res, 413, { error: "too large" }); }
      let body = null;
      try { body = JSON.parse(raw); } catch {}
      const r = await rpc(req, body, ip);
      return send(res, r.status, r.raw || r.json);
    }
    if (url.pathname === "/") return send(res, 200, "Lean AMM backend: /pools, /tokens?q=, /token-info?mints=, POST /rpc\n", "text/plain");
    send(res, 404, { error: "not found" });
  } catch (e) {
    send(res, 502, { error: String(e.message || e) });
  }
});
server.listen(PORT, () => console.log(`lean-amm backend on :${PORT}, upstream ${UPSTREAM.includes("helius") ? "helius" : UPSTREAM}`));
