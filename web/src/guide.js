const $ = id => document.getElementById(id);
const root = document.documentElement;
$("theme").onclick = () => {
  root.dataset.theme = root.dataset.theme === "night" ? "blue" : "night";
  try { localStorage.setItem("theme", root.dataset.theme); } catch {}
};
const contents = $("contents"), input = $("find");
const compact = matchMedia("(max-width: 860px)");
function layout() { contents.open = !compact.matches; }
layout();
compact.addEventListener("change", layout);
const sections = [...document.querySelectorAll("article section")];
const links = [...contents.querySelectorAll("nav a")];
const text = sections.map(s => s.textContent.toLowerCase());
const disclosures = [...document.querySelectorAll("article details")];
const openBefore = new Set();
function search() {
  const q = input.value.toLowerCase().trim();
  if (q && !input.dataset.searching) {
    openBefore.clear();
    for (const d of disclosures) if (d.open) openBefore.add(d);
    input.dataset.searching = "1";
  }
  let total = 0;
  sections.forEach((s, i) => {
    const hide = q && !text[i].includes(q);
    s.hidden = links[i].hidden = Boolean(hide);
    if (!hide) total++;
  });
  for (const d of disclosures) d.open = q ? d.textContent.toLowerCase().includes(q) : openBefore.has(d);
  if (!q) delete input.dataset.searching;
  $("matches").textContent = total + (total === 1 ? " section" : " sections");
  $("matches").hidden = !q;
  $("noMatches").hidden = total !== 0;
  if (compact.matches) contents.open = !!q && total > 0;
  else if (q) contents.open = true;
  markSection();
}
input.addEventListener("input", search);
$("clearQuery").onclick = () => { input.value = ""; search(); input.focus(); };
input.addEventListener("keydown", e => {
  if (e.key === "Enter") links.find(x => !x.hidden)?.click();
});
document.addEventListener("click", e => {
  const link = e.target.closest('a[href^="#"]');
  if (!link) return;
  if (input.value && !contents.contains(link)) { input.value = ""; search(); }
  if (compact.matches) contents.open = false;
  if (link.id === "skip") { e.preventDefault(); $("main").focus(); }
});
function markSection() {
  const top = $("nav").offsetHeight + 62;
  let active;
  for (const s of sections) {
    if (s.hidden) continue;
    if (!active || s.getBoundingClientRect().top <= top) active = s;
  }
  for (const link of links) {
    if (link.hash.slice(1) === active?.id) link.setAttribute("aria-current", "location");
    else link.removeAttribute("aria-current");
  }
}
markSection();
addEventListener("scroll",markSection,{ passive:true });
addEventListener("hashchange", () => {
  const target = $(location.hash.slice(1));
  if (target?.hidden && input.value) { input.value = ""; search(); target.scrollIntoView(); }
  markSection();
});
function enableCopy(button, content, label) {
  let timer;
  button.onclick = async () => {
    clearTimeout(timer);
    try {
      await navigator.clipboard.writeText(content());
      label.textContent = "Copied";
    } catch {
      const range = document.createRange();
      range.selectNodeContents(button.id === "copyServer" ? button.firstElementChild : button.previousElementSibling);
      getSelection().removeAllRanges();
      getSelection().addRange(range);
      label.textContent = "Selected";
    }
    timer = setTimeout(() => label.textContent = "Copy", 2100);
  };
}
if ($("copyServer")) enableCopy($("copyServer"), () => $("copyServer").dataset.copy, $("copyServer").querySelector("b"));
for (const block of document.querySelectorAll("pre")) {
  const frame = document.createElement("div"), btn = document.createElement("button");
  frame.className = "codeframe";
  block.setAttribute("tabindex","0");
  block.replaceWith(frame);
  btn.type = "button"; btn.textContent = "Copy";
  frame.append(block, btn);
  enableCopy(btn, () => block.textContent, btn);
}

// Six decimals, the same integer divisions as a direct v1 swap.
const units = amount => (amount / 1_000_000n).toString() + "." + (amount % 1_000_000n).toString().padStart(6, "0");
function updateExample() {
  const size = BigInt($("tradeSize").value);
  const fee = BigInt($("tradeFee").value), slip = BigInt($("tradeSlip").value);
  const input = size * 1_000_000n;
  const net = input * (10000n - fee) / 10000n;
  const out = net * 4_000_000_000n / (1_000_000_000n + net);
  $("sent").textContent = size + " A";
  $("exampleFee").textContent = units(input - net) + " A";
  $("exampleResult").textContent = units(out) + " B";
  $("exampleMin").textContent = units(out * (10000n - slip) / 10000n) + " B";
  $("impact").textContent = ((1 - Number(out) / (4 * Number(net))) * 100).toFixed(2) + "%";
  const points = Array.from({length:91},(_,i) => {
    const x = i / 90;
    return (12 + x * 336) + "," + (12 + 112 * (2 - 2 / (1 + x)));
  });
  $("curveLine").setAttribute("points",points.join(" "));
  const x = 12 + Number(net) / 1e9 * 336;
  const y = 12 + Number(out) / 2e9 * 112;
  $("curveDot").setAttribute("cx",x);
  $("curveDot").setAttribute("cy",y);
  $("curveDashes").setAttribute("d","M12 "+y+" H"+x+" V128");
}
if ($("tradeSize")) {
  for (const id of ["tradeSize","tradeFee","tradeSlip"]) $(id).oninput = updateExample;
  $("resetTrade").onclick = () => {
    $("tradeSize").value = "10"; $("tradeFee").value = "30"; $("tradeSlip").value = "50"; updateExample();
  };
  updateExample();
}
