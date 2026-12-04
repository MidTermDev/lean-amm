// node scripts/proof-gen.mjs NAME MODULE NAMESPACE > Spec/Auto/NAME.lean
// The theorem that the build Spec/Built/NAME.lean (scripts/spec-gen.mjs) refines the Lean source NAMESPACE.entrypoint
// (in MODULE), with its proof left to `refine_auto` (Spec/Auto.lean). What the tactic needs about this build is
// found here, in its decoded instructions: where lean-svm's account walk was compiled (`SkipLoopAt`, each one
// checked by the kernel).
import { readFileSync } from 'fs';
const [name, mod, ns] = process.argv.slice(2);
const built = readFileSync(`Spec/Built/${name}.lean`, 'utf8');
const body = built.slice(built.indexOf(`def ${name}Is`), built.indexOf(`theorem ${name}_insns`));
const is = [...body.matchAll(/^\s+(\..*?),?$/gm)].map((m) => m[1]);
const loops = [];
for (let pc = 0; pc + 12 < is.length; pc++) {
  const m = is[pc].match(/^\.jmp true 0x10 (\d+) \(\.imm 0x0\) (\d+)$/), l = is[pc + 1].match(/^\.load 1 (\d+) (\d+) 0x0$/);
  if (!m || !l) continue;
  const [N, exit, T, C] = [m[1], m[2], l[1], l[2]];
  const want = [`.jmp true 0x10 ${N} (.imm 0x0) ${exit}`, `.load 1 ${T} ${C} 0x0`, `.jmp true 0x10 ${T} (.imm 0xff) ${pc + 6}`,
    `.alu true 0xb0 ${T} (.reg ${C})`, `.alu true 0x0 ${T} (.imm 0x8)`, `.ja ${pc + 10}`, `.load 8 ${T} ${C} 0x50`,
    `.alu true 0x0 ${T} (.imm 0x2867)`, `.alu true 0x50 ${T} (.imm 0xfffffffffffffff8)`, `.alu true 0x0 ${T} (.reg ${C})`,
    `.alu true 0x0 ${N} (.imm 0xffffffffffffffff)`, `.alu true 0xb0 ${C} (.reg ${T})`, `.ja ${pc}`];
  if (want.every((w, i) => is[pc + i] === w) && new Set([N, T, C]).size === 3) loops.push({ pc, exit, N, T, C });
}
// Branches whose two paths meet again (a diamond, perhaps with diamonds inside): branch ↦ meeting point.
const heads = new Set(loops.map((l) => l.pc)), memo = new Map();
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
is.forEach((x, b) => { if (x.startsWith('.jmp') && !heads.has(b) && join(b) !== null) joins.push(`${b} => ${join(b)}`); });
console.log(`import Spec.Auto
import Spec.Built.${name}
import ${mod}

/-! ${name}: the build refines its Lean source, proven by \`refine_auto\` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM
${loops.map((l) => `
theorem ${name}_loop_${l.pc} : SkipLoopAt Built.${name}Is ${l.pc} ${l.exit} ${l.N} ${l.T} ${l.C} := by simp [SkipLoopAt]`).join('')}

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem ${name}_refines : Refines Built.${name} ${ns}.entrypoint := by
  refine_auto ${name} ${ns} [${loops.map((l) => `${name}_loop_${l.pc}`).join(', ')}]
    [${joins.join(', ')}]

end Spec.Auto`);
