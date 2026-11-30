// The page's way to the chain: the page asks here, and this asks the RPC node named by HELIUS_RPC_URL
// (`vercel env add HELIUS_RPC_URL production`; any mainnet RPC URL will do), whose key so never reaches
// the browser; without one, mainnet's public RPC, which refuses browsers but not servers. Only what the
// page needs is passed on: listing this program's pools, reading accounts (and a wallet's token
// accounts, for its token list), sending and following a transaction. It is not an open RPC proxy.
const UPSTREAM = process.env.HELIUS_RPC_URL || process.env.RPC_URL || "https://api.mainnet-beta.solana.com";
const PROGRAM = process.env.LEAN_AMM_PROGRAM || "AMXwyCL9aEBrbEWdMEi1ro89VCwPhNrQPdeRkGCf9n8E";
const ALLOWED = new Set([
  "getProgramAccounts", "getMultipleAccounts", "getAccountInfo", "getBalance", "getLatestBlockhash",
  "getMinimumBalanceForRentExemption", "getBlockHeight", "getSignatureStatuses", "sendTransaction",
  "simulateTransaction", "getTokenAccountBalance", "getSlot", "getTokenAccountsByOwner",
]);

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
