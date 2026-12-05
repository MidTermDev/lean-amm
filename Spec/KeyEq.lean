import Spec.Loops

/-!
# lean-svm's 32-byte key comparison, in any build

lean-svm compiles `pubkeyEq p q` inline: four word compares that leave early to a common end with a flag
register set. `KeyEqAt` says a build has that shape at a place (whatever registers: A, B the words, F the flag,
L the last word's scratch, PA/PB the bases, o/q the offsets); `key_eq` runs it as one step (M: the register the last flag passes through), the flag
`keyEqB env p q`, the value the source's `pubkeyEq` returns (`pubkeyEq_eq`). The paths of the comparison then
never reach the rest of a proof.
-/

set_option linter.unusedSimpArgs false

namespace Spec
open LeanSVM

def keyEqB (s : SvmState) (p q : UInt64) : Bool :=
  s.readU64 p == s.readU64 q && s.readU64 (p + 8) == s.readU64 (q + 8) &&
    s.readU64 (p + 16) == s.readU64 (q + 16) && s.readU64 (p + 24) == s.readU64 (q + 24)

theorem pubkeyEq_eq (p q : UInt64) (s : SvmState) : pubkeyEq p q s = .ok (keyEqB s p q) s := by
  unfold pubkeyEq keyEqB
  simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure]
  by_cases e0 : s.readU64 p = s.readU64 q <;> by_cases e1 : s.readU64 (p + 8) = s.readU64 (q + 8) <;>
    by_cases e2 : s.readU64 (p + 16) = s.readU64 (q + 16) <;> simp [e0, e1, e2, SolanaM.bind, rawLoadU64, SolanaM.pure]

/-- The comparison at `p`, ending at `p + 23`. -/
def KeyEqAt (is : Array Insn) (p A B F L M PA PB : Nat) (o q : UInt64) : Prop :=
  is.getD p .bad = .load 8 A PA o ∧ is.getD (p + 1) .bad = .load 8 B PB q ∧
  is.getD (p + 2) .bad = .alu true 0xb0 F (.imm 1) ∧ is.getD (p + 3) .bad = .jmp true 0x10 A (.reg B) (p + 5) ∧
  is.getD (p + 4) .bad = .alu true 0xb0 F (.imm 0) ∧ is.getD (p + 5) .bad = .jmp true 0x50 A (.reg B) (p + 23) ∧
  is.getD (p + 6) .bad = .load 8 A PA (o + 8) ∧ is.getD (p + 7) .bad = .load 8 B PB (q + 8) ∧
  is.getD (p + 8) .bad = .jmp true 0x10 A (.reg B) (p + 11) ∧ is.getD (p + 9) .bad = .alu true 0xb0 F (.imm 0) ∧
  is.getD (p + 10) .bad = .ja (p + 23) ∧
  is.getD (p + 11) .bad = .load 8 A PA (o + 16) ∧ is.getD (p + 12) .bad = .load 8 B PB (q + 16) ∧
  is.getD (p + 13) .bad = .jmp true 0x10 A (.reg B) (p + 16) ∧ is.getD (p + 14) .bad = .alu true 0xb0 F (.imm 0) ∧
  is.getD (p + 15) .bad = .ja (p + 23) ∧
  is.getD (p + 16) .bad = .load 8 A PA (o + 24) ∧ is.getD (p + 17) .bad = .load 8 L PB (q + 24) ∧
  is.getD (p + 18) .bad = .alu true 0xb0 0 (.imm 1) ∧ is.getD (p + 19) .bad = .jmp true 0x10 A (.reg L) (p + 21) ∧
  is.getD (p + 20) .bad = .alu true 0xb0 0 (.imm 0) ∧ is.getD (p + 21) .bad = .alu true 0xb0 M (.reg 0) ∧
  is.getD (p + 22) .bad = .alu true 0xb0 F (.reg M)

/-- The registers the comparison may change, and the ones it leaves. -/
abbrev KeyRegs (A B F L M PA PB : Nat) : Prop :=
  A ≠ B ∧ A ≠ F ∧ A ≠ 0 ∧ B ≠ F ∧ B ≠ 0 ∧ F ≠ 0 ∧ PA ≠ A ∧ PA ≠ B ∧ PA ≠ F ∧ PA ≠ 0 ∧
  PB ≠ A ∧ PB ≠ B ∧ PB ≠ F ∧ PB ≠ 0 ∧ L ≠ A ∧ L ≠ F ∧ L ≠ 0 ∧ M ≠ F ∧ M ≠ 0

theorem halts_congr_reg {is : Array Insn} {r r' : Nat → UInt64} {pc : Nat} {f : List Frame} {e : SvmState} {o : Out}
    (hr : ∀ i, r i = r' i) (h : Halts is ⟨r, pc, f, e⟩ o) : Halts is ⟨r', pc, f, e⟩ o := by
  rw [← funext hr]; exact h

theorem halts_frame6 {is : Array Insn} {reg r' : Nat → UInt64} {J : Nat} {fr : List Frame} {env : SvmState}
    {o : Out} {A B F L M : Nat} {v : UInt64} (h : Halts is ⟨r', J, fr, env⟩ o)
    (hr : ∀ i, i ≠ A → i ≠ B → i ≠ L → i ≠ M → i ≠ 0 → i ≠ F → r' i = reg i) (hF : r' F = v) :
    Halts is ⟨set (set (set (set (set (set reg A (r' A)) B (r' B)) L (r' L)) M (r' M)) 0 (r' 0)) F v, J, fr, env⟩ o := by
  refine halts_congr_reg (fun i => ?_) h
  simp only [set]
  by_cases a : i = F
  · subst a; simp [hF]
  by_cases b : i = 0
  · subst b; simp [a]
  by_cases m : i = M
  · subst m; simp [a, b]
  by_cases c : i = L
  · subst c; simp [a, b, m]
  by_cases d : i = B
  · subst d; simp [a, b, c, m]
  by_cases e : i = A
  · subst e; simp [a, b, c, d, m]
  simp [a, b, c, d, e, m, hr i e d c m b a]

theorem key_eq {is : Array Insn} {p A B F L M PA PB : Nat} {o q : UInt64} (hk : KeyEqAt is p A B F L M PA PB o q)
    (hd : KeyRegs A B F L M PA PB) {out : Out} {reg : Nat → UInt64} {fr : List Frame} {env : SvmState}
    (h : Halts is ⟨reg, p, fr, env⟩ out) : ∃ a b l m z : UInt64,
      Halts is ⟨set (set (set (set (set (set reg A a) B b) L l) M m) 0 z) F
        (if keyEqB env (reg PA + o) (reg PB + q) then 1 else 0), p + 23, fr, env⟩ out := by
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21,
    k22⟩ := hk
  obtain ⟨dAB, dAF, dA0, dBF, dB0, dF0, dPA, dPB', dPF, dP0, dQA, dQB, dQF, dQ0, dLA, dLF, dL0, dMF, dM0⟩ := hd
  have := dAB.symm; have := dAF.symm; have := dA0.symm; have := dBF.symm; have := dB0.symm; have := dF0.symm
  have := dPA.symm; have := dPB'.symm; have := dPF.symm; have := dP0.symm; have := dQA.symm; have := dQB.symm
  have := dQF.symm; have := dQ0.symm; have := dLA.symm; have := dLF.symm; have := dL0.symm
  have := dMF.symm; have := dM0.symm
  simp only [keyEqB, UInt64.add_assoc, UInt64.reduceAdd]
  by_cases e0 : env.readU64 (reg PA + o) = env.readU64 (reg PB + q)
  · by_cases e1 : env.readU64 (reg PA + (o + 8)) = env.readU64 (reg PB + (q + 8))
    · by_cases e2 : env.readU64 (reg PA + (o + 16)) = env.readU64 (reg PB + (q + 16))
      · by_cases e3 : env.readU64 (reg PA + (o + 24)) = env.readU64 (reg PB + (q + 24))
        · iterate 17 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, k0, k1,
            k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, e0, e1,
            e2, e3, *] at h)
          exact ⟨_, _, _, _, _, halts_frame6 h (by intro i a b c d e f; simp [set, a, b, c, d, e, f]) (by simp [set, e0, e1, e2, e3, *])⟩
        · iterate 18 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, k0, k1,
            k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, e0, e1,
            e2, e3, *] at h)
          exact ⟨_, _, _, _, _, halts_frame6 h (by intro i a b c d e f; simp [set, a, b, c, d, e, f]) (by simp [set, e0, e1, e2, e3, *])⟩
      · iterate 13 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, k0, k1,
          k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, e0, e1,
          e2, *] at h)
        exact ⟨_, _, _, _, _, halts_frame6 h (by intro i a b c d e f; simp [set, a, b, c, d, e, f]) (by simp [set, e0, e1, e2, *])⟩
    · iterate 10 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, k0, k1,
        k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, e0, e1,
        *] at h)
      exact ⟨_, _, _, _, _, halts_frame6 h (by intro i a b c d e f; simp [set, a, b, c, d, e, f]) (by simp [set, e0, e1, *])⟩
  · iterate 6 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, Nat.add_assoc, k0, k1,
      k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, e0, *] at h)
    exact ⟨_, _, _, _, _, halts_frame6 h (by intro i a b c d e f; simp [set, a, b, c, d, e, f]) (by simp [set, e0, *])⟩

end Spec
