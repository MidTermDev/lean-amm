import Spec.Loops
import LeanSVM.CPI

/-!
# lean-svm's `zeroWords`, in any build

`zeroWords base off n` (LeanSVM/CPI.lean) stores a zero word at `base + off`, `base + off + 8`, …, `n` times. lean-svm
compiles its tail call to a loop of 7 instructions (N counts down, O the offset, B the base, T a scratch register).
`zw` is the memory it leaves, on either side: `zeroWords_eq` for the source, `zero_loop` for the build.
-/

set_option linter.unusedSimpArgs false

namespace Spec
open LeanSVM

/-- `n` zero words stored from `b + o` up, one after the other. -/
def zw (s : SvmState) (b o : UInt64) : Nat → SvmState
  | 0 => s
  | k + 1 => zw (s.writeU64 (b + o) 0) b (o + 8) k

theorem zeroWords_eq (b : UInt64) : ∀ (n : Nat) (o w : UInt64) (s : SvmState), w.toNat = n →
    CPI.zeroWords b o w s = .ok () (zw s b o n) := by
  intro n
  induction n with
  | zero =>
    intro o w s hw
    have hz : w = 0 := UInt64.toNat_inj.mp (by simpa using hw)
    subst hz
    rw [CPI.zeroWords.eq_def]; rfl
  | succ k ih =>
    intro o w s hw
    have hne : (w == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro e; rw [e] at hw; simp at hw
    have hk : (w - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le]
      · simp [hw]
      · rw [UInt64.le_iff_toNat_le]; simp; omega
    rw [CPI.zeroWords.eq_def]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
    rw [ih (o + 8) (w - 1) _ hk]; rfl

/-- The source's `zeroWords`, as a rewrite. -/
theorem zeroWords_apply (b o w : UInt64) (s : SvmState) : CPI.zeroWords b o w s = .ok () (zw s b o w.toNat) :=
  zeroWords_eq b _ o w s rfl

/-- The loop at `p`, leaving to `p + 7`. -/
def ZeroLoopAt (is : Array Insn) (p B O N T : Nat) : Prop :=
  is.getD p .bad = .jmp true 0x10 N (.imm 0) (p + 7) ∧
  is.getD (p + 1) .bad = .alu true 0xb0 T (.reg B) ∧
  is.getD (p + 2) .bad = .alu true 0x0 T (.reg O) ∧
  is.getD (p + 3) .bad = .store 8 T (.imm 0) 0 ∧
  is.getD (p + 4) .bad = .alu true 0x0 O (.imm 8) ∧
  is.getD (p + 5) .bad = .alu true 0x0 N (.imm 0xffffffffffffffff) ∧
  is.getD (p + 6) .bad = .ja p

abbrev ZeroRegs (B O N T : Nat) : Prop := B ≠ O ∧ B ≠ N ∧ B ≠ T ∧ O ≠ N ∧ O ≠ T ∧ N ≠ T

theorem halts_congr_reg' {is : Array Insn} {r r' : Nat → UInt64} {pc : Nat} {f : List Frame} {e : SvmState}
    {o : Out} (hr : ∀ i, r i = r' i) (h : Halts is ⟨r, pc, f, e⟩ o) : Halts is ⟨r', pc, f, e⟩ o := by
  rw [← funext hr]; exact h

/-- The loop as one step: N ends zero, O and T anything, and the memory `zw`. -/
theorem zero_loop {is : Array Insn} {p B O N T : Nat} (hl : ZeroLoopAt is p B O N T) (hd : ZeroRegs B O N T)
    {o : Out} : ∀ (reg : Nat → UInt64) (frames : List Frame) (env : SvmState), Halts is ⟨reg, p, frames, env⟩ o →
    ∃ u t, Halts is ⟨set (set (set reg N 0) O u) T t, p + 7, frames, zw env (reg B) (reg O) (reg N).toNat⟩ o := by
  suffices ∀ n reg frames env, (reg N).toNat = n → Halts is ⟨reg, p, frames, env⟩ o →
      ∃ u t, Halts is ⟨set (set (set reg N 0) O u) T t, p + 7, frames, zw env (reg B) (reg O) n⟩ o from
    fun reg frames env => this _ reg frames env rfl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hl
  obtain ⟨dBO, dBN, dBT, dON, dOT, dNT⟩ := hd
  have := dBO.symm; have := dBN.symm; have := dBT.symm; have := dON.symm; have := dOT.symm; have := dNT.symm
  intro n
  induction n with
  | zero =>
    intro reg frames env hr h
    have hz : reg N = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    rw [halts_iff] at h
    simp [step, h0, Src.get, jumpTaken, hz] at h
    refine ⟨reg O, reg T, halts_congr_reg' (fun i => ?_) h⟩
    by_cases a : i = T <;> by_cases b : i = O <;> by_cases c : i = N <;> simp_all [set, zw]
  | succ n ih =>
    intro reg frames env hr h
    have hz : reg N ≠ 0 := by intro e; rw [e] at hr; simp at hr
    have hn : (reg N + 18446744073709551615).toNat = n := by
      rw [UInt64.toNat_add]; have := (reg N).toNat_lt; simp; omega
    iterate 7 (rw [halts_iff] at h; simp [step, set, store, Src.get, alu64, jumpTaken, hz, h0, h1, h2, h3, h4, h5,
      h6, Nat.add_assoc, *] at h)
    obtain ⟨u, t, hh⟩ := ih _ frames _ (by simp [set, *]) h
    refine ⟨u, t, ?_⟩
    have e : zw env (reg B) (reg O) (n + 1) = zw (env.writeU64 (reg B + reg O) 0) (reg B) (reg O + 8) n := rfl
    rw [e]
    simp only [set_apply, *, ite_false] at hh
    refine halts_congr_reg' (fun i => ?_) hh
    by_cases a : i = T <;> by_cases b : i = O <;> by_cases c : i = N <;> simp_all [set]

end Spec
