// node scripts/proof-gen.mjs NAME MODULE NAMESPACE [laid_out] > Spec/Auto/NAME.lean
// The theorem that the build Spec/Built/NAME.lean (scripts/spec-gen.mjs) refines the Lean source NAMESPACE.entrypoint
// (in MODULE), with its proof left to `refine_auto` (Spec/Auto.lean). What the tactic needs about this build is
// found here, in its decoded instructions: where lean-svm's account walk was compiled (`SkipLoopAt`, each one
// checked by the kernel).
import { readFileSync } from 'fs';
const [name, mod, ns, opt] = process.argv.slice(2);
// laid_out: the theorem is about the inputs the runtime lays out (`RefinesOn InputLaidOut`, Spec/Layout.lean)
const laid = opt === 'laid_out';
const built = readFileSync(`Spec/Built/${name}.lean`, 'utf8');
const body = built.slice(built.indexOf(`def ${name}Is`), built.indexOf(`theorem ${name}_insns`));
const is = [...body.matchAll(/^\s+(\..*?)[,\]]?$/gm)].map((m) => m[1]);
const loops = [];
for (let pc = 0; pc + 12 < is.length; pc++) {
  const m = is[pc].match(/^\.jmp true 0x10 (\d+) \(\.imm 0x0\) (\d+)$/), l = is[pc + 1].match(/^\.load 1 (\d+) (\d+) 0x0$/);
  if (!m || !l) continue;
  const [N, exit, T, C] = [m[1], m[2], l[1], l[2]];
  const want = [`.jmp true 0x10 ${N} (.imm 0x0) ${exit}`, `.load 1 ${T} ${C} 0x0`, `.jmp true 0x10 ${T} (.imm 0xff) ${pc + 6}`,
    `.alu true 0xb0 ${T} (.reg ${C})`, `.alu true 0x0 ${T} (.imm 0x8)`, `.ja ${pc + 10}`, `.load 8 ${T} ${C} 0x50`,
    `.alu true 0x0 ${T} (.imm 0x2867)`, `.alu true 0x50 ${T} (.imm 0xfffffffffffffff8)`, `.alu true 0x0 ${T} (.reg ${C})`,
    `.alu true 0x0 ${N} (.imm 0xffffffffffffffff)`, `.alu true 0xb0 ${C} (.reg ${T})`, `.ja ${pc}`];
  // (its other shape: the stride added to the cursor, then copied)
  const want2 = [...want.slice(0, 5), `.ja ${pc + 11}`, ...want.slice(6, 9), `.alu true 0x0 ${C} (.reg ${T})`,
    `.alu true 0xb0 ${T} (.reg ${C})`, `.alu true 0x0 ${N} (.imm 0xffffffffffffffff)`, `.alu true 0xb0 ${C} (.reg ${T})`, `.ja ${pc}`];
  if (new Set([N, T, C]).size !== 3) continue;
  if (want.every((w, i) => is[pc + i] === w)) loops.push({ pc, exit, N, T, C, k: 'SkipLoopAt' });
  else if (want2.every((w, i) => is[pc + i] === w)) loops.push({ pc, exit, N, T, C, k: 'SkipLoop2At' });
}
// lean-svm's multiply-and-divide callee (Spec/MulDiv.lean's SlowAt and DivLoopAt, read from there): q ↦ p.
const norm = (x, env) => x.replace(/\((\w) \+ (\d+)\)/g, (_, v, k) => env[v] + +k).replace(/\b([pq])\b/g, (_, v) => env[v])
  .replace(/0x[0-9a-f]+|\d+/g, (n) => BigInt(n).toString());
const pattern = (name) => {
  const def = readFileSync('Spec/MulDiv.lean', 'utf8').split(`def ${name} `)[1].split('\n\n')[0];
  return [...def.matchAll(/is\.getD (\(\w \+ \d+\)|\w) \.bad = (.*?)(?: ∧)?$/gm)].map((m) => [m[1], m[2]]);
};
const at = (pat, env) => pat.every(([i, x]) => { const k = +norm(i, env); return k < is.length && norm(is[k], env) === norm(x, env); });
const slows = [];
for (let p = 0; p < is.length; p++) if (at(pattern('DivLoopAt'), { p }))
  for (let q = 0; q < is.length; q++) if (at(pattern('SlowAt'), { p, q })) slows.push({ q, p });
// lean-svm's inline 32-byte key comparison (Spec/KeyEq.lean's KeyEqAt): p ↦ registers and offsets.
const keys = [];
const hx = (n) => '0x' + n.toString(16);
for (let p = 0; p + 22 < is.length; p++) {
  const l0 = is[p].match(/^\.load 8 (\d+) (\d+) (0x[0-9a-f]+)$/), l1 = is[p + 1].match(/^\.load 8 (\d+) (\d+) (0x[0-9a-f]+)$/);
  const m2 = is[p + 2].match(/^\.alu true 0xb0 (\d+) \(\.imm 0x1\)$/), l17 = is[p + 17].match(/^\.load 8 (\d+) /),
    m21 = is[p + 21].match(/^\.alu true 0xb0 (\d+) \(\.reg 0\)$/);
  if (!l0 || !l1 || !m2 || !l17 || !m21) continue;
  const [A, PA, o] = [l0[1], l0[2], BigInt(l0[3])], [B, PB, q] = [l1[1], l1[2], BigInt(l1[3])], F = m2[1], L = l17[1], Mr = m21[1];
  const J = p + 23, M = (1n << 64n) - 1n, ld = (r, b, k) => `.load 8 ${r} ${b} ${hx((k) & M)}`;
  const want = [ld(A, PA, o), ld(B, PB, q), `.alu true 0xb0 ${F} (.imm 0x1)`, `.jmp true 0x10 ${A} (.reg ${B}) ${p + 5}`,
    `.alu true 0xb0 ${F} (.imm 0x0)`, `.jmp true 0x50 ${A} (.reg ${B}) ${J}`,
    ld(A, PA, o + 8n), ld(B, PB, q + 8n), `.jmp true 0x10 ${A} (.reg ${B}) ${p + 11}`, `.alu true 0xb0 ${F} (.imm 0x0)`, `.ja ${J}`,
    ld(A, PA, o + 16n), ld(B, PB, q + 16n), `.jmp true 0x10 ${A} (.reg ${B}) ${p + 16}`, `.alu true 0xb0 ${F} (.imm 0x0)`, `.ja ${J}`,
    ld(A, PA, o + 24n), ld(L, PB, q + 24n), `.alu true 0xb0 0 (.imm 0x1)`, `.jmp true 0x10 ${A} (.reg ${L}) ${p + 21}`,
    `.alu true 0xb0 0 (.imm 0x0)`, `.alu true 0xb0 ${Mr} (.reg 0)`, `.alu true 0xb0 ${F} (.reg ${Mr})`];
  if (want.every((w, i) => is[p + i] === w)) keys.push({ p, args: `${A} ${B} ${F} ${L} ${Mr} ${PA} ${PB} ${hx(o)} ${hx(q)}`, regs: `${A} ${B} ${F} ${L} ${Mr} ${PA} ${PB}` });
}
// lean-svm's walk calling a compiled nextCursor (Spec/SkipCall.lean's SkipCallAt, NextFnAt): pc ↦ registers.
const nextFns = [];
for (let f = 0; f + 11 < is.length; f++) {
  const m = is[f].match(/^\.load 1 (\d+) 1 0x0$/);
  if (!m) continue;
  const T = m[1];
  const want = [`.load 1 ${T} 1 0x0`, `.jmp true 0x10 ${T} (.imm 0xff) ${f + 6}`, `.alu true 0xb0 ${T} (.reg 1)`,
    `.alu true 0x0 ${T} (.imm 0x8)`, `.alu true 0xb0 0 (.reg ${T})`, `.exit`, `.load 8 ${T} 1 0x50`,
    `.alu true 0x0 ${T} (.imm 0x2867)`, `.alu true 0x50 ${T} (.imm 0xfffffffffffffff8)`, `.alu true 0x0 1 (.reg ${T})`,
    `.alu true 0xb0 0 (.reg 1)`, `.exit`];
  if (want.every((w, i) => is[f + i] === w) && +T >= 2 && +T <= 5) nextFns.push({ f, T });
}
const walks = [];
for (let pc = 0; pc + 6 < is.length; pc++) {
  const m = is[pc].match(/^\.jmp true 0x10 (\d+) \(\.imm 0x0\) (\d+)$/), c = is[pc + 1].match(/^\.alu true 0xb0 1 \(\.reg (\d+)\)$/),
    k = is[pc + 2].match(/^\.call (\d+)$/);
  if (!m || !c || !k) continue;
  const [N, exit, C, F] = [m[1], m[2], c[1], +k[1]];
  const fn = nextFns.find((x) => x.f === F);
  const want = [`.jmp true 0x10 ${N} (.imm 0x0) ${exit}`, `.alu true 0xb0 1 (.reg ${C})`, `.call ${F}`, `.alu true 0xb0 1 (.reg 0)`,
    `.alu true 0x0 ${N} (.imm 0xffffffffffffffff)`, `.alu true 0xb0 ${C} (.reg 1)`, `.ja ${pc}`];
  if (fn && want.every((w, i) => is[pc + i] === w) && N !== C && [N, C].every((r) => +r >= 6 && +r <= 9))
    walks.push({ pc, args: `${exit} ${N} ${C} ${F} ${fn.T}` });
}
// (and each other call of it)
const ncalls = [];
is.forEach((x, p) => {
  const k = x.match(/^\.call (\d+)$/), fn = k && nextFns.find((f) => f.f === +k[1]);
  if (fn && !walks.some((w) => w.pc + 2 === p)) ncalls.push({ p, args: `${fn.f} ${fn.T}` });
});
// lean-svm's zeroWords loop (Spec/ZeroWords.lean's ZeroLoopAt): p ↦ registers.
const zeros = [];
for (let p = 0; p + 6 < is.length; p++) {
  const m = is[p].match(/^\.jmp true 0x10 (\d+) \(\.imm 0x0\) (\d+)$/), t = is[p + 1].match(/^\.alu true 0xb0 (\d+) \(\.reg (\d+)\)$/),
    o = is[p + 2].match(/^\.alu true 0x0 (\d+) \(\.reg (\d+)\)$/);
  if (!m || !t || !o || +m[2] !== p + 7) continue;
  const [N, T, B, O] = [m[1], t[1], t[2], o[2]];
  const want = [`.jmp true 0x10 ${N} (.imm 0x0) ${p + 7}`, `.alu true 0xb0 ${T} (.reg ${B})`, `.alu true 0x0 ${T} (.reg ${O})`,
    `.store 8 ${T} (.imm 0x0) 0x0`, `.alu true 0x0 ${O} (.imm 0x8)`, `.alu true 0x0 ${N} (.imm 0xffffffffffffffff)`, `.ja ${p}`];
  if (want.every((w, i) => is[p + i] === w) && new Set([N, T, B, O]).size === 4) zeros.push({ p, args: `${B} ${O} ${N} ${T}` });
}
// Branches whose two paths meet again (a diamond, perhaps with diamonds inside): branch ↦ meeting point.
const heads = new Set([...loops.map((l) => l.pc), ...ncalls.map((c) => c.p), ...walks.map((w) => w.pc), ...zeros.map((z) => z.p), ...slows.flatMap((c) => [c.q, c.p]), ...keys.map((k) => k.p)]), memo = new Map();
const walk = (p) => {
  const seq = [];
  while (seq.length < 400 && p < is.length && !seq.includes(p)) {
    seq.push(p);
    const x = is[p];
    if (/^\.(exit|bad|call)/.test(x)) break;
    let m;
    if ((m = x.match(/^\.ja (\d+)$/))) p = +m[1];
    else if (x.startsWith('.lddw')) p += 2;
    else if (x.startsWith('.jmp')) { const j = heads.has(p) ? null : join(p); if (j === null) break; p = j; }
    else p += 1;
  }
  return seq;
};
const join = (b) => {
  if (memo.has(b)) return memo.get(b);
  memo.set(b, null);
  const s1 = walk(+is[b].match(/(\d+)$/)[1]), s2 = new Set(walk(b + 1));
  const j = s1.find((p) => s2.has(p)) ?? null;
  memo.set(b, j);
  return j;
};
const joins = [];
// (not those inside a key comparison: key_eq crosses it whole)
const inKey = (b) => keys.some((k) => b > k.p && b < k.p + 23);
is.forEach((x, b) => { if (x.startsWith('.jmp') && !heads.has(b) && !inKey(b) && join(b) !== null) joins.push(`${b} => ${join(b)}`); });
console.log(`import Spec.Auto
import Spec.Built.${name}
import ${mod}

/-! ${name}: the build refines its Lean source, proven by \`refine_auto\` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM
${loops.map((l) => `
theorem ${name}_loop_${l.pc} : ${l.k} Built.${name}Is ${l.pc} ${l.exit} ${l.N} ${l.T} ${l.C} := by simp [${l.k}]`).join('')}${keys.map((k) => `
theorem ${name}_key_${k.p} : KeyEqAt Built.${name}Is ${k.p} ${k.args} := by simp [KeyEqAt]
theorem ${name}_keyr_${k.p} : KeyRegs ${k.regs} := by decide`).join('')}${walks.map((w) => `
theorem ${name}_walk_${w.pc} : SkipCallFact Built.${name}Is ${w.pc} ${w.args} := by
  simp [SkipCallFact, SkipCallAt, NextFnAt]`).join('')}${ncalls.map((c) => `
theorem ${name}_ncall_${c.p} : NextCallAt Built.${name}Is ${c.p} ${c.args} := by simp [NextCallAt, NextFnAt]`).join('')}${zeros.map((z) => `
theorem ${name}_zero_${z.p} : ZeroLoopAt Built.${name}Is ${z.p} ${z.args} := by simp [ZeroLoopAt]`).join('')}${slows.map((c) => `
theorem ${name}_slow_${c.q} : SlowAt Built.${name}Is ${c.q} ${c.p} := by simp [SlowAt]
theorem ${name}_div_${c.p} : DivLoopAt Built.${name}Is ${c.p} := by simp [DivLoopAt]`).join('')}

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem ${name}_refines : ${laid ? 'RefinesOn InputLaidOut' : 'Refines'} Built.${name} ${ns}.entrypoint := by
  refine_auto ${name} ${ns} [${[...loops.map((l) => `${name}_loop_${l.pc}`), ...keys.map((k) => `${name}_key_${k.p}`), ...zeros.map((z) => `${name}_zero_${z.p}`), ...walks.map((w) => `${name}_walk_${w.pc}`), ...ncalls.map((c) => `${name}_ncall_${c.p}`)].join(', ')}]
    [${joins.join(', ')}]${slows.length ? ` calls [${slows.map((c) => `${name}_slow_${c.q} ${name}_div_${c.p}`).join(', ')}]` : ''}${laid ? ' laid_out' : ''}

end Spec.Auto`);
