import Spec.Loops

/-!
# lean-svm's account walk, `nextCursor` a function of its own

In larger builds (the AMM's, the CPI examples') lean-svm keeps `nextCursor` as a function (`NextFnAt`: 12
instructions, `r0 := nextAcc r1`, T its scratch register) and compiles `skipAccounts` to a loop calling it
(`SkipCallAt`: 7 instructions, N counting down, C the cursor, both registers a call keeps). `skip_call`: the loop
as one step, ending where `skipAccounts` does.
-/

set_option linter.unusedSimpArgs false

namespace Spec
open LeanSVM

/-- The compiled `nextCursor` at `f`. -/
def NextFnAt (is : Array Insn) (f T : Nat) : Prop :=
  is.getD f .bad = .load 1 T 1 0 ∧
  is.getD (f + 1) .bad = .jmp true 0x10 T (.imm 0xff) (f + 6) ∧
  is.getD (f + 2) .bad = .alu true 0xb0 T (.reg 1) ∧
  is.getD (f + 3) .bad = .alu true 0x0 T (.imm 8) ∧
  is.getD (f + 4) .bad = .alu true 0xb0 0 (.reg T) ∧
  is.getD (f + 5) .bad = .exit ∧
  is.getD (f + 6) .bad = .load 8 T 1 0x50 ∧
  is.getD (f + 7) .bad = .alu true 0x0 T (.imm 0x2867) ∧
  is.getD (f + 8) .bad = .alu true 0x50 T (.imm 0xfffffffffffffff8) ∧
  is.getD (f + 9) .bad = .alu true 0x0 1 (.reg T) ∧
  is.getD (f + 10) .bad = .alu true 0xb0 0 (.reg 1) ∧
  is.getD (f + 11) .bad = .exit

/-- The walk at `pc`, calling `nextCursor` at `F`, leaving to `exit`. -/
def SkipCallAt (is : Array Insn) (pc exit N C F : Nat) : Prop :=
  is.getD pc .bad = .jmp true 0x10 N (.imm 0) exit ∧
  is.getD (pc + 1) .bad = .alu true 0xb0 1 (.reg C) ∧
  is.getD (pc + 2) .bad = .call F ∧
  is.getD (pc + 3) .bad = .alu true 0xb0 1 (.reg 0) ∧
  is.getD (pc + 4) .bad = .alu true 0x0 N (.imm 0xffffffffffffffff) ∧
  is.getD (pc + 5) .bad = .alu true 0xb0 C (.reg 1) ∧
  is.getD (pc + 6) .bad = .ja pc

/-- The registers: N and C kept by a call (r6..r9), T the callee's scratch (r2..r5). -/
abbrev SkipCallRegs (N C T : Nat) : Prop :=
  6 ≤ N ∧ N ≤ 9 ∧ 6 ≤ C ∧ C ≤ 9 ∧ N ≠ C ∧ 2 ≤ T ∧ T ≤ 5

theorem halts_congr_reg2 {is : Array Insn} {r r' : Nat → UInt64} {pc : Nat} {f : List Frame} {e : SvmState}
    {o : Out} (hr : ∀ i, r i = r' i) (h : Halts is ⟨r, pc, f, e⟩ o) : Halts is ⟨r', pc, f, e⟩ o := by
  rw [← funext hr]; exact h

/-- The registers a return puts back are the ones the call saved. -/
@[simp] theorem ite_chain5 (r : Nat → UInt64) (i : Nat) : (if i = 10 then r 10 else if i = 9 then r 9 else
    if i = 8 then r 8 else if i = 7 then r 7 else if i = 6 then r 6 else r i) = r i := by
  repeat' split
  all_goals subst_vars; rfl

@[simp] theorem ite_chain4 (r : Nat → UInt64) (i : Nat) : (if i = 9 then r 9 else
    if i = 8 then r 8 else if i = 7 then r 7 else if i = 6 then r 6 else r i) = r i := by
  repeat' split
  all_goals subst_vars; rfl

set_option maxHeartbeats 1000000 in
theorem skip_call {is : Array Insn} {pc exit N C F T : Nat} (hl : SkipCallAt is pc exit N C F)
    (hf : NextFnAt is F T) (hd : SkipCallRegs N C T) {o : Out} :
    ∀ (reg : Nat → UInt64) (frames : List Frame) (env : SvmState), frames.length + 1 < 64 →
    Halts is ⟨reg, pc, frames, env⟩ o →
    ∃ a b t s, skipV env (reg C) (reg N).toNat = s ∧
      Halts is ⟨set (set (set (set (set reg N 0) C s) 0 a) 1 b) T t, exit, frames, env⟩ o := by
  suffices ∀ n reg frames env, (reg N).toNat = n → frames.length + 1 < 64 → Halts is ⟨reg, pc, frames, env⟩ o →
      ∃ a b t, Halts is ⟨set (set (set (set (set reg N 0) C (skipV env (reg C) n)) 0 a) 1 b) T t, exit, frames,
        env⟩ o from
    fun reg frames env hfr h => let ⟨a, b, t, h'⟩ := this _ reg frames env rfl hfr h; ⟨a, b, t, _, rfl, h'⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hl
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hf
  obtain ⟨hN6, hN9, hC6, hC9, hNC, hT2, hT5⟩ := hd
  have hN0 : N ≠ 0 := by omega
  have hN1 : N ≠ 1 := by omega
  have hNT : N ≠ T := by omega
  have hC0 : C ≠ 0 := by omega
  have hC1 : C ≠ 1 := by omega
  have hCT : C ≠ T := by omega
  have hT0 : T ≠ 0 := by omega
  have hT1 : T ≠ 1 := by omega
  have hN10 : N ≠ 10 := by omega
  have hC10 : C ≠ 10 := by omega
  have := hNC.symm; have := hN0.symm; have := hN1.symm; have := hNT.symm; have := hC0.symm; have := hC1.symm
  have := hCT.symm; have := hT0.symm; have := hT1.symm
  intro n
  induction n with
  | zero =>
    intro reg frames env hr _ h
    have hz : reg N = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    rw [halts_iff] at h
    simp [step, h0, Src.get, jumpTaken, hz] at h
    refine ⟨reg 0, reg 1, reg T, halts_congr_reg2 (fun i => ?_) h⟩
    by_cases a : i = T <;> by_cases b : i = 1 <;> by_cases c : i = 0 <;> by_cases d : i = C <;>
      by_cases e : i = N <;> simp_all [set, skipV]
  | succ n ih =>
    intro reg frames env hr hfr h
    have hz : reg N ≠ 0 := by intro e; rw [e] at hr; simp at hr
    have hn : (reg N + 18446744073709551615).toNat = n := by
      rw [UInt64.toNat_add]; have := (reg N).toNat_lt; simp; omega
    have hfr' : ¬ 64 ≤ frames.length + 1 := by omega
    have hdup := u8_toUInt64_eq (env.readU8 (reg C)) 255 (by decide)
    by_cases hd : env.readU8 (reg C) = 0xFF
    · have hd' : (env.readU8 (reg C)).toUInt64 = 255 := hdup.mpr hd
      iterate 15 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', hfr', h0, h1, h2,
        h3, h4, h5, h6, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, Nat.add_assoc, *] at h)
      obtain ⟨a, b, t, hh⟩ := ih _ frames env (by simp [set, ite_chain4, *]) hfr h
      refine ⟨a, b, t, halts_congr_reg2 (fun i => ?_) hh⟩
      by_cases a : i = T <;> by_cases b : i = 1 <;> by_cases c : i = 0 <;> by_cases d : i = C <;>
        by_cases e : i = N <;> simp_all [set, skipV, nextAcc, UInt64.add_comm]
    · have hd' : (env.readU8 (reg C)).toUInt64 ≠ 255 := fun e => hd (hdup.mp e)
      iterate 13 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hz, hd', hfr', h0, h1, h2,
        h3, h4, h5, h6, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, Nat.add_assoc, *] at h)
      obtain ⟨a, b, t, hh⟩ := ih _ frames env (by simp [set, ite_chain4, *]) hfr h
      refine ⟨a, b, t, halts_congr_reg2 (fun i => ?_) hh⟩
      by_cases a : i = T <;> by_cases b : i = 1 <;> by_cases c : i = 0 <;> by_cases d : i = C <;>
        by_cases e : i = N <;> simp_all [set, skipV, nextAcc, UInt64.add_comm]

/-- A call of the compiled `nextCursor` at `p`. -/
def NextCallAt (is : Array Insn) (p F T : Nat) : Prop := is.getD p .bad = .call F ∧ NextFnAt is F T

set_option maxHeartbeats 1000000 in
/-- The call as one step: `r0` the next cursor, `r1` and the scratch T anything. -/
theorem next_call {is : Array Insn} {p F T : Nat} (hk : NextCallAt is p F T) (hT : 2 ≤ T ∧ T ≤ 5) {o : Out}
    (reg : Nat → UInt64) (frames : List Frame) (env : SvmState) (hfr : frames.length + 1 < 64)
    (h : Halts is ⟨reg, p, frames, env⟩ o) :
    ∃ b t, Halts is ⟨set (set (set reg 0 (nextAcc env (reg 1))) 1 b) T t, p + 1, frames, env⟩ o := by
  obtain ⟨h0, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hk
  obtain ⟨hT2, hT5⟩ := hT
  have hT0 : T ≠ 0 := by omega
  have hT1 : T ≠ 1 := by omega
  have := hT0.symm; have := hT1.symm
  have : T ≠ 6 := by omega
  have : T ≠ 7 := by omega
  have : T ≠ 8 := by omega
  have : T ≠ 9 := by omega
  have : T ≠ 10 := by omega
  have hfr' : ¬ 64 ≤ frames.length + 1 := by omega
  have hdup := u8_toUInt64_eq (env.readU8 (reg 1)) 255 (by decide)
  by_cases hd : env.readU8 (reg 1) = 0xFF
  · have hd' : (env.readU8 (reg 1)).toUInt64 = 255 := hdup.mpr hd
    iterate 9 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hd', hfr', h0, f0, f1, f2, f3,
      f4, f5, f6, f7, f8, f9, f10, f11, Nat.add_assoc, *] at h)
    refine ⟨reg 1 + (env.readU64 (reg 1 + 80) + 10343 &&& 18446744073709551608),
      env.readU64 (reg 1 + 80) + 10343 &&& 18446744073709551608, halts_congr_reg2 (fun i => ?_) h⟩
    by_cases a : i = T <;> by_cases b : i = 1 <;> by_cases c : i = 0 <;> simp_all [set, nextAcc, UInt64.add_comm]
  · have hd' : (env.readU8 (reg 1)).toUInt64 ≠ 255 := fun e => hd (hdup.mp e)
    iterate 7 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hd', hfr', h0, f0, f1, f2, f3,
      f4, f5, f6, f7, f8, f9, f10, f11, Nat.add_assoc, *] at h)
    refine ⟨reg 1, reg 1 + 8, halts_congr_reg2 (fun i => ?_) h⟩
    by_cases a : i = T <;> by_cases b : i = 1 <;> by_cases c : i = 0 <;> simp_all [set, nextAcc, UInt64.add_comm]

/-- The walk and the function it calls, as one fact for `refine_auto`. -/
def SkipCallFact (is : Array Insn) (pc exit N C F T : Nat) : Prop := SkipCallAt is pc exit N C F ∧ NextFnAt is F T

end Spec
