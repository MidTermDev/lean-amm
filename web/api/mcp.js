import { readFileSync } from "node:fs";
import { Buffer } from "node:buffer";
import { PROGRAM, ammTools, handleMcp, protocols } from "../src/mcp.js";
import { V2_ENABLED } from "../src/v2deployment.js";

// Use the web app's fixed backend. No request can select the host, program or RPC method.
const win = {};
try {
  new Function("window", readFileSync(new URL("../config.js", import.meta.url), "utf8"))(win);
} catch { throw Error("AMM configuration unavailable"); }
const { api, program } = win.LEAN_AMM;
const tools = ammTools(async (method, params) => {
  const v2Read = V2_ENABLED && (
    (method === "getGenesisHash" && params.length === 0) ||
    (method === "getMinimumBalanceForRentExemption" && params[0] === 165 && params[1]?.commitment === "confirmed")
  );
  if (program !== PROGRAM || !/^https:\/\/[a-z0-9.-]+\/?$/i.test(api) ||
      (!v2Read && !["getProgramAccounts", "getMultipleAccounts"].includes(method))) throw Error();
  const r = await fetch(new URL("/rpc", api), {
    method: "POST", redirect: "error", signal: AbortSignal.timeout(10000),
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
  });
  if (!r.ok) throw Error();
  const j = await r.json();
  if (j?.error || j?.id !== 1 || j?.jsonrpc !== "2.0") throw Error();
  return j.result;
});

export default async function handler(req, res) {
  res.setHeader("Cache-Control", "no-store");
  const fail = (status, code, message) => res.status(status).json({ jsonrpc: "2.0", id: null, error: { code, message } });
  if (req.headers.origin && req.headers.origin !== "https://amm.leanclient.app")
    return fail(403, -32600, "Origin rejected");
  if (req.method !== "POST") { res.setHeader("Allow", "POST"); return res.status(405).end(); }
  const version = req.headers["mcp-protocol-version"];
  if (version !== undefined && !protocols.includes(version)) return fail(400, -32600, "Unsupported MCP version");
  if (!/^application\/json(?:\s*;|$)/i.test(req.headers["content-type"] || ""))
    return fail(415, -32600, "Expected application/json");
  let message;
  try {
    let raw = req.body;
    if (Buffer.isBuffer(raw)) raw = raw.toString("utf8");
    if (typeof raw !== "string") raw = JSON.stringify(raw);
    if (Buffer.byteLength(raw) > 16384) return fail(413, -32600, "Request too large");
    message = JSON.parse(raw);
  } catch { return fail(400, -32700, "Invalid JSON"); }
  try {
    const out = await handleMcp(tools, message);
    if (!out) return res.status(202).end();
    return res.status(out.error?.code === -32600 ? 400 : 200).json(out);
  } catch { return fail(500, -32603, "Tool unavailable"); }
}
