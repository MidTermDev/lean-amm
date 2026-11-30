// The market page: reads the program's pools from an RPC node, quotes with the program's own formulas
// (amm.js), and hands every transaction to the user's wallet to sign. No key, no fee, no server.

import { Buffer } from "buffer";
import { Connection, PublicKey } from "@solana/web3.js";
import { getWallets } from "@wallet-standard/app";
import * as amm from "./amm.js";

globalThis.Buffer = globalThis.Buffer || Buffer;
const cfg = window.LEAN_AMM || {};
const $ = (id) => document.getElementById(id);

// ------------------------------------------------------------------ settings

// the default is this site's own relay (/api/rpc): mainnet's public RPC refuses browsers
const absolute = (u) => (u.startsWith("/") ? location.origin + u : u);
const settings = {
  rpc: localStorage.getItem("amm.rpc") || absolute(cfg.rpc || "/api/rpc"),
  slip: Number(localStorage.getItem("amm.slip") || 50), // hundredths of a percent
  prio: Number(localStorage.getItem("amm.prio") || 20000),
};
let connection = new Connection(settings.rpc, "confirmed");
const program = cfg.program ? new PublicKey(cfg.program) : null;
const cluster = cfg.cluster || "mainnet-beta";
const chain = cluster === "mainnet-beta" ? "solana:mainnet" : `solana:${cluster}`;
const explorer = (kind, id) => cluster === "mainnet-beta" ? `https://solscan.io/${kind}/${id}` : `https://explorer.solana.com/${kind}/${id}?cluster=${cluster === "localnet" ? "custom&customUrl=" + encodeURIComponent(settings.rpc) : cluster}`;

// ------------------------------------------------------------------ tokens

const KNOWN = {
  So11111111111111111111111111111111111111112: "SOL",
  EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v: "USDC",
  Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB: "USDT",
  JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN: "JUP",
  DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263: "BONK",
  mSoLzYCxHdYgdzU16g5QSh3i5K3z3KZK7ytfqcJm7So: "mSOL",
  J1toso1uCk3RLmjorhTtrVwY9HJ7X8V9yYac6Y7kGCPn: "JitoSOL",
  "2b1kV6DkPAnxd5ixfnxCpjxmKwqjjaYmCZfHsFu24GXo": "PYUSD",
  B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111: "LEAN", // Lean Client's token (leanclient.app)
};
const symbols = new Map(Object.entries(KNOWN));
const METAPLEX = new PublicKey("metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s");
const short = (k) => { const s = k.toBase58(); return s.slice(0, 4) + "…" + s.slice(-4); };
// a name read from a token's metadata can be anyone's: only the known mints go by their name alone
const sym = (mint) => { const k = mint.toBase58(); return KNOWN[k] || (symbols.has(k) ? `${symbols.get(k)} (${k.slice(0, 4)})` : short(mint)); };
const clean = (s) => s.replace(/\0/g, "").trim().slice(0, 12);

/** Names for unknown mints: a Token-2022 mint's own metadata, or else its Metaplex metadata. */
async function learnSymbols(mints) {
  const unknown = [...new Set(mints.map((m) => m.toBase58()))].filter((m) => !symbols.has(m)).map((m) => new PublicKey(m));
  for (let i = 0; i < unknown.length; i += 100) {
    const part = unknown.slice(i, i + 100);
    const metas = part.map((m) => PublicKey.findProgramAddressSync([Buffer.from("metadata"), METAPLEX.toBuffer(), m.toBuffer()], METAPLEX)[0]);
    const [mintInfos, metaInfos] = await Promise.all([connection.getMultipleAccountsInfo(part), connection.getMultipleAccountsInfo(metas)]);
    part.forEach((m, k) => {
      const d = mintInfos[k]?.data;
      if (d && d.length > 166 && mintInfos[k].owner.equals(amm.TOKEN_2022)) {
        for (let o = 166; o + 4 <= d.length;) {
          const t = d.readUInt16LE(o), len = d.readUInt16LE(o + 2);
          if (t === 0) break;
          if (t === 19 && len > 72) {
            const nameLen = d.readUInt32LE(o + 4 + 64);
            const symAt = o + 4 + 68 + nameLen;
            const symLen = d.readUInt32LE(symAt);
            if (symLen > 0 && symLen < 20) symbols.set(m.toBase58(), clean(d.subarray(symAt + 4, symAt + 4 + symLen).toString()));
          }
          o += 4 + len;
        }
      }
      const md = metaInfos[k]?.data;
      if (!symbols.has(m.toBase58()) && md && md.length > 105) {
        const nameLen = md.readUInt32LE(65);
        const symAt = 69 + nameLen;
        if (symAt + 4 < md.length) {
          const symLen = md.readUInt32LE(symAt);
          if (symLen > 0 && symLen < 20) symbols.set(m.toBase58(), clean(md.subarray(symAt + 4, symAt + 4 + symLen).toString()));
        }
      }
    });
  }
}

// ------------------------------------------------------------------ amounts

function parseUnits(text, decimals) {
  const t = String(text).trim().replace(/,/g, "");
  if (!/^\d*\.?\d*$/.test(t) || t === "" || t === ".") return null;
  const [w, f = ""] = t.split(".");
  if (f.length > decimals) return null;
  return BigInt(w || "0") * 10n ** BigInt(decimals) + BigInt((f + "0".repeat(decimals)).slice(0, decimals) || "0");
}
function fmt(units, decimals, digits = 6) {
  const neg = units < 0n; let u = neg ? -units : units;
  const base = 10n ** BigInt(decimals);
  const whole = u / base;
  let frac = (u % base).toString().padStart(decimals, "0").slice(0, Math.min(decimals, digits)).replace(/0+$/, "");
  return (neg ? "-" : "") + whole.toLocaleString("en-US") + (frac ? "." + frac : "");
}
const ratio = (a, decA, b, decB) => Number(a) / 10 ** decA / (Number(b) / 10 ** decB);
const num = (x) => (x >= 1000 ? x.toLocaleString("en-US", { maximumFractionDigits: 2 }) : x >= 1 ? x.toPrecision(6) : x.toPrecision(4));

// ------------------------------------------------------------------ the wallet

let wallet = null, account = null, user = null;
const wallets = getWallets();
const usable = () => wallets.get().filter((w) => w.chains?.some((c) => c.startsWith("solana:")) && w.features["standard:connect"] && w.features["solana:signTransaction"]);

function showWallets() {
  const list = $("walletList"); list.innerHTML = "";
  const ws = usable();
  $("noWallet").hidden = ws.length > 0;
  for (const w of ws) {
    const b = document.createElement("button");
    b.className = "w";
    b.innerHTML = `<img alt="" src="${w.icon}"><span></span>`;
    b.querySelector("span").textContent = w.name;
    b.onclick = async () => {
      try {
        const r = await w.features["standard:connect"].connect();
        const acc = (r.accounts || w.accounts)[0];
        if (!acc) throw new Error("the wallet gave no account");
        wallet = w; account = acc; user = new PublicKey(acc.address);
        localStorage.setItem("amm.wallet", w.name);
        $("walletDialog").close();
        onWallet();
      } catch (e) { toast(`Could not connect: ${e.message || e}`, "bad"); }
    };
    list.append(b);
  }
}
wallets.on("register", showWallets);

function onWallet() {
  $("connect").textContent = user ? short(user) : "Connect wallet";
  refreshBalances().then(render);
}

async function walletSign(tx) {
  const bytes = tx.serialize({ requireAllSignatures: false, verifySignatures: false });
  const [out] = await wallet.features["solana:signTransaction"].signTransaction({ transaction: bytes, account, chain });
  return connection.sendRawTransaction(out.signedTransaction, { maxRetries: 5 });
}

// ------------------------------------------------------------------ the state

let pools = [];
let balances = { sol: 0n, tokens: new Map() }; // token account address → amount
const sel = { swap: 0, aToB: true, liq: 0, tab: "dep", lastDep: "A" };

async function loadPools() {
  if (!program) { pools = []; render(); return; }
  try {
    const found = await amm.fetchPools(connection, program);
    const mints = found.flatMap((p) => [p.mintA, p.mintB]);
    const infos = [];
    for (let i = 0; i < mints.length; i += 100) infos.push(...(await connection.getMultipleAccountsInfo(mints.slice(i, i + 100))));
    // pools with liquidity first (deepest by shares), then the empty ones
    const deep = (p) => p.resA >= 10n ** BigInt(Math.max(0, p.decA - 4)) && p.resB >= 10n ** BigInt(Math.max(0, p.decB - 4));
    pools = found.map((p, k) => ({ ...p, progA: infos[2 * k]?.owner || amm.TOKEN, progB: infos[2 * k + 1]?.owner || amm.TOKEN }))
      .sort((x, y) => Number(deep(y)) - Number(deep(x)) || (y.shares > x.shares ? 1 : y.shares < x.shares ? -1 : 0));
    await learnSymbols(mints).catch(() => {});
    $("poolsSub").textContent = `${pools.length} pool${pools.length === 1 ? "" : "s"} of the program, read from the chain.`;
    $("h-pools").textContent = pools.length.toLocaleString("en-US");
    status("live", "live");
  } catch (e) {
    $("poolsSub").textContent = `Could not read the pools from ${settings.rpc}: ${e.message || e}. Try another RPC in Settings.`;
    status("down", "unreachable");
  }
  await refreshBalances();
  render();
}

async function refreshBalances() {
  if (!user) return;
  const accs = new Set();
  for (const p of pools) {
    const u = amm.userAccounts(p, user);
    accs.add(u.a.toBase58()); accs.add(u.b.toBase58()); accs.add(u.lp.toBase58());
  }
  const keys = [...accs].map((a) => new PublicKey(a));
  const tokens = new Map();
  for (let i = 0; i < keys.length; i += 100) {
    const infos = await connection.getMultipleAccountsInfo(keys.slice(i, i + 100));
    infos.forEach((x, k) => tokens.set(keys[i + k].toBase58(), x && x.data.length >= 72 ? x.data.readBigUInt64LE(64) : 0n));
  }
  balances = { sol: BigInt(await connection.getBalance(user)), tokens };
}

/** What the user can spend of a pool's token: for SOL, what is in the wallet less a little for fees. */
function spendable(p, side) {
  if (!user) return 0n;
  const mint = side === "A" ? p.mintA : p.mintB;
  if (mint.equals(amm.WSOL)) { const s = balances.sol - 10_000_000n; return s > 0n ? s : 0n; }
  return balances.tokens.get(amm.userAccounts(p, user)[side === "A" ? "a" : "b"].toBase58()) || 0n;
}
const lpHeld = (p) => (user ? balances.tokens.get(amm.userAccounts(p, user).lp.toBase58()) || 0n : 0n);

// ------------------------------------------------------------------ rendering

function poolOptions(selectId, selected) {
  const s = $(selectId); s.innerHTML = "";
  if (!pools.length) { s.innerHTML = `<option>No pools yet</option>`; return; }
  pools.forEach((p, k) => {
    const o = document.createElement("option");
    o.value = k; o.selected = k === selected;
    o.textContent = `${sym(p.mintA)} / ${sym(p.mintB)} · ${(p.fee / 100).toString()}% · ${short(p.address)}`;
    s.append(o);
  });
}

function fact(label, value, warn = false) { return `<div class="${warn ? "warn" : ""}"><span>${label}</span><b>${value}</b></div>`; }

function renderSwap() {
  const p = pools[sel.swap];
  const go = $("swapGo");
  if (!p) { $("swapInTok").textContent = $("swapOutTok").textContent = "—"; go.disabled = true; go.textContent = program ? "No pools yet" : "Not deployed yet"; return; }
  const [mi, mo, di, dO, ri, ro] = sel.aToB ? [p.mintA, p.mintB, p.decA, p.decB, p.resA, p.resB] : [p.mintB, p.mintA, p.decB, p.decA, p.resB, p.resA];
  $("swapInTok").textContent = sym(mi); $("swapOutTok").textContent = sym(mo);
  const bal = spendable(p, sel.aToB ? "A" : "B");
  $("swapBal").textContent = user ? fmt(bal, di) : "—";
  const amount = parseUnits($("swapIn").value, di);
  const out = amount ? amm.swapOut(ri, ro, amount, p.fee) : 0n;
  const min = amm.atLeast(out, settings.slip);
  $("swapOut").value = out ? fmt(out, dO, dO) : "";
  $("swapMin").textContent = out ? `${fmt(min, dO)} ${sym(mo)}` : "—";
  let facts = "";
  if (ri > 0n && ro > 0n) {
    const spot = ratio(ro, dO, ri, di);
    facts += fact("Price", `1 ${sym(mi)} = ${num(spot)} ${sym(mo)}`);
    if (amount && out) {
      const exec = ratio(out, dO, amount, di);
      const impact = Math.max(0, 1 - exec / (spot * (1 - p.fee / 10000)));
      facts += fact("Price impact", `${(impact * 100).toFixed(2)}%`, impact > 0.05);
      facts += fact("Pool fee (to liquidity providers)", `${fmt((amount * BigInt(p.fee)) / 10000n, di)} ${sym(mi)}`);
    }
    facts += fact("Platform fee", "0");
  }
  $("swapFacts").innerHTML = facts;
  go.disabled = !(user && amount && out > 0n && amount <= bal && program);
  go.textContent = !user ? "Connect a wallet" : !amount ? "Enter an amount" : amount > bal ? `Not enough ${sym(mi)}` : !out ? "Too small to swap" : "Swap";
  if (!user) go.disabled = false;
}

function renderPools() {
  const q = $("poolSearch").value.trim().toLowerCase();
  const rows = pools.map((p, k) => ({ p, k })).filter(({ p }) => !q ||
    [sym(p.mintA), sym(p.mintB), p.mintA.toBase58(), p.mintB.toBase58(), p.address.toBase58()].some((s) => s.toLowerCase().includes(q)));
  if (!rows.length) {
    $("poolRows").innerHTML = `<tr><td colspan="6" class="empty">${!program ? "The program is not deployed yet." : pools.length ? "No pool matches." : "No pools yet. Open the first one below."}</td></tr>`;
    return;
  }
  $("poolRows").innerHTML = rows.map(({ p, k }) => {
    const empty = !(p.resA >= 10n ** BigInt(Math.max(0, p.decA - 4)) && p.resB >= 10n ** BigInt(Math.max(0, p.decB - 4)));
    const price = empty ? "empty" : `1 ${sym(p.mintA)} = ${num(ratio(p.resB, p.decB, p.resA, p.decA))} ${sym(p.mintB)}`;
    const held = lpHeld(p);
    const share = held > 0n && p.shares > 0n ? `${((Number(held) / Number(p.shares)) * 100).toPrecision(3)}%` : "—";
    return `<tr><td class="pair">${sym(p.mintA)} / ${sym(p.mintB)}<small><a href="${explorer("account", p.address.toBase58())}" target="_blank" rel="noopener">${short(p.address)}</a></small></td>
      <td><span class="chip">${p.fee / 100}%</span></td>
      <td class="num">${fmt(p.resA, p.decA, 2)} ${sym(p.mintA)}<br>${fmt(p.resB, p.decB, 2)} ${sym(p.mintB)}</td>
      <td class="num">${price}</td><td class="num">${share}</td>
      <td><button class="act" data-swap="${k}">Swap</button><button class="act" data-liq="${k}">Provide</button></td></tr>`;
  }).join("");
}

function renderLiquidity() {
  const p = pools[sel.liq];
  const dep = $("depGo"), wd = $("wdGo");
  $("tabDep").setAttribute("aria-selected", sel.tab === "dep"); $("tabWd").setAttribute("aria-selected", sel.tab === "wd");
  $("depPane").hidden = sel.tab !== "dep"; $("wdPane").hidden = sel.tab !== "wd";
  if (!p) { dep.disabled = wd.disabled = true; return; }
  $("depALab").textContent = sym(p.mintA); $("depBLab").textContent = sym(p.mintB);
  const balA = spendable(p, "A"), balB = spendable(p, "B");
  $("depABal").textContent = user ? fmt(balA, p.decA) : "—"; $("depBBal").textContent = user ? fmt(balB, p.decB) : "—";
  const a = parseUnits($("depA").value, p.decA), b = parseUnits($("depB").value, p.decB);
  let facts = "";
  if (a && b) {
    const q = amm.depositQuote(p, a, b);
    facts += fact("LP tokens", fmt(q.shares, 9)) + fact("You pay", `${fmt(q.payA, p.decA)} ${sym(p.mintA)} + ${fmt(q.payB, p.decB)} ${sym(p.mintB)}`);
    if (p.shares > 0n) facts += fact("Share of the pool", `${((Number(q.shares) / Number(p.shares + q.shares)) * 100).toPrecision(3)}%`);
    else facts += fact("First deposit", "sets the price; 1,000 LP units stay with the pool for ever", true);
    dep.disabled = !(user && q.shares > 0n && q.payA <= balA && q.payB <= balB && program);
    dep.textContent = !user ? "Connect a wallet" : q.payA > balA ? `Not enough ${sym(p.mintA)}` : q.payB > balB ? `Not enough ${sym(p.mintB)}` : q.shares === 0n ? "Too small" : "Deposit";
  } else { dep.disabled = !!user; dep.textContent = user ? "Enter amounts" : "Connect a wallet"; }
  $("depFacts").innerHTML = facts;
  const held = lpHeld(p);
  $("wdBal").textContent = user ? fmt(held, 9) : "—";
  const s = parseUnits($("wdAmt").value, 9);
  if (s) {
    const q = amm.withdrawQuote(p, s);
    $("wdFacts").innerHTML = fact("You receive", `${fmt(q.outA, p.decA)} ${sym(p.mintA)} + ${fmt(q.outB, p.decB)} ${sym(p.mintB)}`) + fact("At least", `${fmt(amm.atLeast(q.outA, settings.slip), p.decA)} + ${fmt(amm.atLeast(q.outB, settings.slip), p.decB)}`);
    wd.disabled = !(user && s <= held && program);
    wd.textContent = !user ? "Connect a wallet" : s > held ? "More than you hold" : "Withdraw";
  } else { $("wdFacts").innerHTML = ""; wd.disabled = !!user; wd.textContent = user ? "Enter an amount" : "Connect a wallet"; }
  if (!user) { dep.disabled = false; wd.disabled = false; }
}

let openMints = { a: null, b: null, decA: null, decB: null };
async function renderOpen() {
  const go = $("openGo");
  const parse = (v) => { const t = v.trim(); if (!t || t.toUpperCase() === "SOL") return t ? amm.WSOL : null; try { return new PublicKey(t); } catch { return undefined; } };
  const a = parse($("openA").value), b = parse($("openB").value);
  let facts = "";
  if (a === undefined || b === undefined) facts += fact("Mint", "not an address", true);
  if (a && b && a.equals(b)) facts += fact("Tokens", "must differ", true);
  if (a && b && !a.equals(b)) {
    if (!openMints.a?.equals(a) || !openMints.b?.equals(b)) {
      openMints = { a, b, decA: null, decB: null };
      const [ia, ib] = await connection.getMultipleAccountsInfo([a, b]).catch(() => [null, null]);
      openMints.decA = ia && ia.data.length >= 82 ? ia.data[44] : null;
      openMints.decB = ib && ib.data.length >= 82 ? ib.data[44] : null;
      await learnSymbols([a, b]).catch(() => {});
    }
    const { decA, decB } = openMints;
    if (decA === null || decB === null) facts += fact("Mint", "not found on this network", true);
    else {
      const x = parseUnits($("openAmtA").value, decA), y = parseUnits($("openAmtB").value, decB);
      const existing = pools.filter((p) => (p.mintA.equals(a) && p.mintB.equals(b)) || (p.mintA.equals(b) && p.mintB.equals(a)));
      if (existing.length) facts += fact("Already open", `${existing.length} pool${existing.length > 1 ? "s" : ""} of this pair`, true);
      if (x && y) {
        facts += fact("Opening price", `1 ${sym(a)} = ${num(ratio(y, decB, x, decA))} ${sym(b)}`);
        facts += fact("LP tokens", fmt(amm.firstShares(x, y) > amm.LOCKED ? amm.firstShares(x, y) - amm.LOCKED : 0n, 9));
      }
      facts += fact("Rent, kept in the pool's accounts", "about 0.009 SOL");
      go.disabled = !(user && x && y && program && amm.firstShares(x, y) > amm.LOCKED);
      go.textContent = !user ? "Connect a wallet" : !(x && y) ? "Enter both first deposits" : "Open the pool";
      if (!user) go.disabled = false;
      $("openFacts").innerHTML = facts;
      return;
    }
  }
  $("openFacts").innerHTML = facts;
  go.disabled = !!user; go.textContent = user ? "Enter two tokens" : "Connect a wallet";
  if (!user) go.disabled = false;
}

function render() {
  if (sel.swap >= pools.length) sel.swap = 0;
  if (sel.liq >= pools.length) sel.liq = 0;
  poolOptions("swapPool", sel.swap); poolOptions("liqPool", sel.liq);
  renderSwap(); renderPools(); renderLiquidity(); renderOpen();
}

// ------------------------------------------------------------------ actions

function toast(text, kind = "", link = null) {
  const t = document.createElement("div");
  t.className = `toast px ${kind}`;
  t.textContent = text;
  if (link) { const a = document.createElement("a"); a.href = link; a.target = "_blank"; a.rel = "noopener"; a.textContent = " View ↗"; t.append(a); }
  $("toasts").append(t);
  setTimeout(() => t.remove(), kind === "bad" ? 12000 : 8000);
}

async function run(button, label, build, after) {
  if (!user) { showWallets(); $("walletDialog").showModal(); return; }
  const was = button.textContent;
  button.disabled = true; button.textContent = "Waiting for the wallet…";
  try {
    const built = await build();
    button.textContent = "Sending…";
    const sig = await amm.send(connection, user, built, walletSign);
    toast(`${label}: done.`, "ok", explorer("tx", sig));
    if (after) await after(built);
  } catch (e) {
    toast(`${label}: ${amm.explain(e)}`, "bad");
  } finally {
    button.textContent = was;
    await loadPools();
  }
}

$("swapGo").onclick = () => {
  const p = pools[sel.swap]; if (!p && user) return;
  run($("swapGo"), "Swap", () => {
    const [di, ri, ro] = sel.aToB ? [p.decA, p.resA, p.resB] : [p.decB, p.resB, p.resA];
    const amount = parseUnits($("swapIn").value, di);
    const out = amm.swapOut(ri, ro, amount, p.fee);
    return amm.swapTx(program, p, user, sel.aToB, amount, amm.atLeast(out, settings.slip), settings.prio);
  }, () => { $("swapIn").value = ""; });
};
$("depGo").onclick = () => {
  const p = pools[sel.liq]; if (!p && user) return;
  run($("depGo"), "Deposit", () => {
    const a = parseUnits($("depA").value, p.decA), b = parseUnits($("depB").value, p.decB);
    const q = amm.depositQuote(p, a, b);
    return amm.depositTx(program, p, user, a, b, amm.atLeast(q.shares, settings.slip), settings.prio);
  }, () => { $("depA").value = $("depB").value = ""; });
};
$("wdGo").onclick = () => {
  const p = pools[sel.liq]; if (!p && user) return;
  run($("wdGo"), "Withdraw", () => {
    const s = parseUnits($("wdAmt").value, 9);
    const q = amm.withdrawQuote(p, s);
    return amm.withdrawTx(program, p, user, s, amm.atLeast(q.outA, settings.slip), amm.atLeast(q.outB, settings.slip), settings.prio);
  }, () => { $("wdAmt").value = ""; });
};
$("openGo").onclick = () => {
  let opened = null;
  run($("openGo"), "Open the pool", async () => {
    const built = await amm.openPoolTx(connection, program, user, openMints.a, openMints.b, Number($("openFee").value), settings.prio);
    opened = built.pool;
    return built;
  }, async () => {
    const x = parseUnits($("openAmtA").value, openMints.decA), y = parseUnits($("openAmtB").value, openMints.decB);
    toast("The pool is open. Now its first deposit, which sets its price.");
    await run($("openGo"), "First deposit", () => amm.depositTx(program, opened, user, x, y, 0n, settings.prio));
  });
};

// ------------------------------------------------------------------ inputs

$("swapPool").onchange = (e) => { sel.swap = Number(e.target.value); renderSwap(); };
$("liqPool").onchange = (e) => { sel.liq = Number(e.target.value); renderLiquidity(); };
$("swapFlip").onclick = () => { sel.aToB = !sel.aToB; $("swapIn").value = ""; renderSwap(); };
$("swapIn").oninput = renderSwap;
$("swapMax").onclick = () => { const p = pools[sel.swap]; if (p && user) { $("swapIn").value = fmt(spendable(p, sel.aToB ? "A" : "B"), sel.aToB ? p.decA : p.decB, 12).replace(/,/g, ""); renderSwap(); } };
$("poolSearch").oninput = renderPools;
$("poolRows").onclick = (e) => {
  const b = e.target.closest("button"); if (!b) return;
  if (b.dataset.swap) { sel.swap = Number(b.dataset.swap); render(); $("swap").scrollIntoView({ behavior: "smooth" }); }
  if (b.dataset.liq) { sel.liq = Number(b.dataset.liq); render(); $("provide").scrollIntoView({ behavior: "smooth" }); }
};
// a deposit follows the pool's price: the amount typed sets the other
function follow(side) {
  const p = pools[sel.liq]; if (!p || p.shares === 0n) { renderLiquidity(); return; }
  if (side === "A") { const a = parseUnits($("depA").value, p.decA); $("depB").value = a ? fmt((a * p.resB + p.resA - 1n) / p.resA, p.decB, p.decB).replace(/,/g, "") : ""; }
  else { const b = parseUnits($("depB").value, p.decB); $("depA").value = b ? fmt((b * p.resA + p.resB - 1n) / p.resB, p.decA, p.decA).replace(/,/g, "") : ""; }
  renderLiquidity();
}
$("depA").oninput = () => follow("A");
$("depB").oninput = () => follow("B");
$("depAMax").onclick = () => { const p = pools[sel.liq]; if (p && user) { $("depA").value = fmt(spendable(p, "A"), p.decA, 12).replace(/,/g, ""); follow("A"); } };
$("depBMax").onclick = () => { const p = pools[sel.liq]; if (p && user) { $("depB").value = fmt(spendable(p, "B"), p.decB, 12).replace(/,/g, ""); follow("B"); } };
$("wdAmt").oninput = renderLiquidity;
document.querySelectorAll(".pcts button").forEach((b) => b.onclick = () => {
  const p = pools[sel.liq]; if (!p) return;
  $("wdAmt").value = fmt((lpHeld(p) * BigInt(b.dataset.p)) / 100n, 9, 9).replace(/,/g, ""); renderLiquidity();
});
$("tabDep").onclick = () => { sel.tab = "dep"; renderLiquidity(); };
$("tabWd").onclick = () => { sel.tab = "wd"; renderLiquidity(); };
for (const id of ["openA", "openB", "openAmtA", "openAmtB"]) $(id).oninput = () => renderOpen();
$("openFee").onchange = () => renderOpen();

$("connect").onclick = async () => {
  if (user) { try { await wallet.features["standard:disconnect"]?.disconnect(); } catch {} wallet = account = user = null; localStorage.removeItem("amm.wallet"); onWallet(); return; }
  showWallets(); $("walletDialog").showModal();
};
$("walletDialog").onclick = (e) => { if (e.target === $("walletDialog")) $("walletDialog").close(); };
$("settings").onclick = () => {
  $("setRpc").value = settings.rpc; $("setSlip").value = settings.slip / 100; $("setPrio").value = settings.prio;
  $("settingsDialog").showModal();
};
$("settingsDialog").onclick = (e) => { if (e.target === $("settingsDialog")) $("settingsDialog").close(); };
$("setSave").onclick = () => {
  settings.rpc = $("setRpc").value.trim() || settings.rpc;
  settings.slip = Math.max(1, Math.min(5000, Math.round(Number($("setSlip").value) * 100) || 50));
  settings.prio = Math.max(0, Math.round(Number($("setPrio").value) || 0));
  localStorage.setItem("amm.rpc", settings.rpc); localStorage.setItem("amm.slip", settings.slip); localStorage.setItem("amm.prio", settings.prio);
  connection = new Connection(settings.rpc, "confirmed");
  $("settingsDialog").close();
  loadPools();
};

// ------------------------------------------------------------------ start

function status(kind, text) {
  $("state").className = `state tag ${kind}`;
  $("state-text").textContent = text;
}
for (const id of ["source", "sourceBtn", "footSource"]) $(id).href = cfg.source || "#";
if (!program) {
  $("notice").textContent = "The program has not been deployed yet: this page will trade once its address is set in config.js.";
  status("down", "not deployed");
} else {
  const link = explorer("account", program.toBase58());
  $("h-program").innerHTML = `<a href="${link}" target="_blank" rel="noopener">${short(program)}</a>`;
  $("footProgram").href = link;
}
// blue and night, as on leanclient.app
const root = document.documentElement;
const showTheme = () => { $("theme-name").textContent = root.dataset.theme === "night" ? "Blue" : "Night"; };
$("theme").onclick = () => {
  root.dataset.theme = root.dataset.theme === "night" ? "blue" : "night";
  try { localStorage.setItem("theme", root.dataset.theme); } catch {}
  showTheme();
};
showTheme();
addEventListener("scroll", () => $("nav").classList.toggle("scrolled", scrollY > 8), { passive: true });
render();
loadPools();
setInterval(() => { if (document.visibilityState === "visible") loadPools(); }, 20000);
// reconnect the wallet used last, once it has registered
setTimeout(async () => {
  const last = localStorage.getItem("amm.wallet");
  const w = usable().find((x) => x.name === last);
  if (!w) return;
  try {
    const r = await w.features["standard:connect"].connect({ silent: true });
    const acc = (r.accounts || w.accounts)[0];
    if (acc) { wallet = w; account = acc; user = new PublicKey(acc.address); onWallet(); }
  } catch {}
}, 400);
