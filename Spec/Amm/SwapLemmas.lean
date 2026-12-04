import Spec.Amm.TransferProof
import Spec.Amm.MulDiv

/-!
# What the swap reads, on two memories agreeing from the input region up

The build and the source keep their stacks at different addresses; every account field, pool word and instruction
byte the swap reads lies in the input region, where the two memories agree, so the two read the same.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

section agree
variable {e s : SvmState}

theorem readU8_agree (h : AgreeFrom inputStart e s) {x : UInt64} (hx : inputStart.toNat ≤ x.toNat) :
    e.readU8 x = s.readU8 x := h x hx

theorem readU16_agree (h : AgreeFrom inputStart e s) {x : UInt64} (hx : inputStart.toNat ≤ x.toNat)
    (hx' : x.toNat + 2 ≤ 2 ^ 64) : e.readU16 x = s.readU16 x := by
  unfold SvmState.readU16
  rw [h x hx, h (x + 1) (by rw [UInt64.toNat_add]; simp; omega)]

theorem readU64_agree (h : AgreeFrom inputStart e s) {x : UInt64} (hx : inputStart.toNat ≤ x.toNat)
    (hx' : x.toNat + 8 ≤ 2 ^ 64) : e.readU64 x = s.readU64 x := h.read64 hx hx'

/-- An address `c` bytes into an account or region in the input region. -/
theorem inIn_add {a : UInt64} (ha : InInput a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
    inputStart.toNat ≤ (a + c).toNat ∧ (a + c).toNat + 2 ^ 20 ≤ 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega

theorem nextAcc_agree (h : AgreeFrom inputStart e s) {c : UInt64} (hc : InInput c) : nextAcc e c = nextAcc s c := by
  unfold nextAcc
  have h0 := inIn_add hc 0 (by decide); simp only [UInt64.add_zero] at h0
  have h80 := inIn_add hc 80 (by decide)
  rw [readU8_agree h h0.1, readU64_agree h h80.1 (by omega)]

theorem keyEq_agree (h : AgreeFrom inputStart e s) {p q : UInt64}
    (hp : inputStart.toNat ≤ p.toNat ∧ p.toNat + 2 ^ 20 ≤ 2 ^ 64)
    (hq : inputStart.toNat ≤ q.toNat ∧ q.toNat + 2 ^ 20 ≤ 2 ^ 64) : keyEq e p q = keyEq s p q := by
  have t : ∀ (a : UInt64), inputStart.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 20 ≤ 2 ^ 64 → ∀ c : UInt64, c.toNat ≤ 24 →
      e.readU64 (a + c) = s.readU64 (a + c) := fun a ha c hc =>
    readU64_agree h (by rw [UInt64.toNat_add]; omega) (by rw [UInt64.toNat_add]; omega)
  have t0 : ∀ (a : UInt64), inputStart.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 20 ≤ 2 ^ 64 →
      e.readU64 a = s.readU64 a := fun a ha => by have := t a ha 0 (by decide); simpa using this
  unfold keyEq
  rw [t0 p hp, t0 q hq, t p hp 8 (by decide), t q hq 8 (by decide), t p hp 16 (by decide), t q hq 16 (by decide),
    t p hp 24 (by decide), t q hq 24 (by decide)]

theorem recorded_agree (h : AgreeFrom inputStart e s) {pool acc off : UInt64} (hp : InInput pool) (ha : InInput acc)
    (ho : off.toNat ≤ 256) : recorded e pool acc off = recorded s pool acc off := by
  unfold recorded
  apply keyEq_agree h
  · have := hp.1; have := hp.2; rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  · exact inIn_add ha 8 (by decide)

theorem poolCheck_agree (h : AgreeFrom inputStart e s) {pool prog : UInt64} (hp : InInput pool)
    (hq : InInput prog) : poolCheck e pool prog = poolCheck s pool prog := by
  unfold poolCheck
  have h2 := inIn_add hp 2 (by decide); have h40 := inIn_add hp 40 (by decide)
  have h80 := inIn_add hp 80 (by decide); have h88 := inIn_add hp 88 (by decide)
  rw [readU8_agree h h2.1, keyEq_agree h h40 (inIn_add hq 0 (by decide) |>.imp (by simp) (by simp)),
    readU64_agree h h80.1 (by omega), readU64_agree h h88.1 (by omega)]

theorem tokenProg_agree (h : AgreeFrom inputStart e s) {acc : UInt64} (ha : InInput acc) :
    tokenProg e acc = tokenProg s acc := by
  unfold tokenProg
  have h8 := inIn_add ha 8 (by decide); have h16 := inIn_add ha 16 (by decide)
  have h24 := inIn_add ha 24 (by decide); have h32 := inIn_add ha 32 (by decide)
  rw [readU64_agree h h8.1 (by omega), readU64_agree h h16.1 (by omega), readU64_agree h h24.1 (by omega),
    readU64_agree h h32.1 (by omega)]

end agree

/-- The source's `mulDiv64`: the exact quotient, or the overflow error exactly when the divisor is 0 or the quotient
does not fit; either way only its 8 bytes of scratch below the stack pointer change. -/
theorem mulDiv64_src (a b d : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat)
    (hin : s.stackSp.toNat ≤ inputStart.toNat) :
    (∃ q s', Math.mulDiv64 a b d s = .ok q s' ∧ 0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧
      AgreeFrom inputStart s' s ∧ s'.cpiHandler = s.cpiHandler ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat) ∨
    (∃ s', Math.mulDiv64 a b d s = .err Err.arithmeticOverflow s' ∧ (d = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat) ∧
      AgreeFrom inputStart s' s ∧ s'.cpiHandler = s.cpiHandler) := by
  rw [Kit.MD.slow_eq]
  have hsp8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp
  unfold Kit.MD.mulDiv64
  simp only [bind_apply, SolanaM.require, stackAlloc, rawStackAlloc, rawLoadU64, UInt64.reduceAdd, UInt64.reduceAnd]
  by_cases hd : d = 0
  · right; refine ⟨s, ?_, Or.inl hd, AgreeFrom.refl _ _, rfl⟩; simp [hd, SolanaM.fail, andThen_err]
  have hd' : 0 < d.toNat := by
    have : d.toNat ≠ 0 := fun e => hd (UInt64.toNat_inj.mp (by simpa using e)); omega
  have hdne : (d != 0) = true := by simpa using hd
  simp only [hdne, ite_true, SolanaM.pure, andThen_ok]
  by_cases hab : (a == 0 || b == 0) = true
  · left
    refine ⟨0, s, by simp [hab, Pure.pure, SolanaM.pure], hd', ?_, AgreeFrom.refl _ _, rfl, by omega, Nat.le_refl _⟩
    simp at hab; rcases hab with rfl | rfl <;> simp
  simp only [hab, Bool.false_eq_true, ite_false]
  by_cases hf : a ||| b ≤ 0xFFFFFFFF
  · left
    refine ⟨a * b / d, s, by simp [hf, Pure.pure, SolanaM.pure], hd', ?_, AgreeFrom.refl _ _, rfl, by omega,
      Nat.le_refl _⟩
    have ha : a.toNat < 2 ^ 32 := by
      have := UInt64.le_iff_toNat_le.mp hf; rw [UInt64.toNat_or] at this
      have := Nat.left_le_or (n := a.toNat) (m := b.toNat); simp at *; omega
    have hb : b.toNat < 2 ^ 32 := by
      have := UInt64.le_iff_toNat_le.mp hf; rw [UInt64.toNat_or] at this
      have := Nat.right_le_or (n := a.toNat) (m := b.toNat); simp at *; omega
    have hm : a.toNat * b.toNat < 2 ^ 64 := by
      have := Nat.mul_le_mul (show a.toNat ≤ 2 ^ 32 - 1 by omega) (show b.toNat ≤ 2 ^ 32 - 1 by omega)
      simp at this; omega
    simp [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt hm]
  simp only [hf, Bool.false_eq_true, ite_false, bind_apply, rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd,
    andThen_ok, rawLoadU64]
  have fr : ∀ (t : SvmState), AgreeFrom inputStart t { s with stackSp := s.stackSp - 8 } →
      AgreeFrom inputStart t s := fun t h => h
  cases hm : Kit.MD.mulDiv128Slow a b d (s.stackSp - 8) { s with stackSp := s.stackSp - 8 } with
  | ok u s1 =>
    obtain ⟨v, rfl, hv⟩ := Kit.MD.mulDiv128Slow_ok _ _ _ _ u _ _ hd hm
    left
    refine ⟨v, ({ s with stackSp := s.stackSp - 8 } : SvmState).writeU64 (s.stackSp - 8) v,
      by simp only [hm, andThen_ok, rawLoadU64, Kit.readU64_writeU64_same], hd', hv, ?_, rfl, ?_, ?_⟩
    · exact fr _ ((AgreeFrom.refl _ _).write64_left _ (by omega))
    · simp; omega
    · simp; omega
  | err c s1 =>
    obtain ⟨hbig, rfl⟩ := Kit.MD.mulDiv128Slow_err _ _ _ _ _ _ _ hd hm
    have hc := Spec.Proofs.slow_err hm
    subst hc
    right
    exact ⟨{ s with stackSp := s.stackSp - 8 }, by simp only [hm, andThen_err], Or.inr hbig, fr _ (AgreeFrom.refl _ _),
      rfl⟩

local notation "is" => Built.lean_amm.insns

/-- A run of the swap's function ends as the source's run `r` does: the same code, returned to the caller, and a
memory agreeing with the source's from `inputStart` up. -/
def Fin (f : Frame) (o : Out) (r : SvmStep Unit) : Prop :=
  ∃ e', Returns is f [] (code r) e' o ∧ AgreeFrom inputStart e' (after r)

theorem fin_exit {pc : Nat} (hx : Built.lean_amm.insns.getD pc .bad = .exit) {rg : Nat → UInt64} {f : Frame} {o : Out} {e' : SvmState}
    {r : SvmStep Unit} (h : Halts is ⟨rg, pc, [f], e'⟩ o) (h0 : rg 0 = code r)
    (hag : AgreeFrom inputStart e' (after r)) : Fin f o r :=
  ⟨e', Returns.congr_v h0.symm (exit_returns hx h), hag⟩

theorem _root_.Spec.AgreeFrom.write8_left {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {p : UInt64} (v : UInt8)
    (hp : p.toNat < lo.toNat) : AgreeFrom lo (a.writeU8 p v) b := by
  intro x hx
  simp only [SvmState.writeU8]
  have : (x == p) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; intro e; subst e; omega
  simp only [this]; exact h x hx

theorem _root_.Spec.AgreeFrom.write32_left {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {p : UInt64} (v : UInt32)
    (hp : p.toNat + 4 ≤ lo.toNat) : AgreeFrom lo (a.writeU32 p v) b := by
  have := lo.toNat_lt
  unfold SvmState.writeU32 SvmState.writeU16
  have t : ∀ k : UInt64, k.toNat < 4 → (p + k).toNat = p.toNat + k.toNat := fun k hk => by
    rw [UInt64.toNat_add]; omega
  refine (((h.write8_left _ (by omega)).write8_left _ ?_).write8_left _ ?_).write8_left _ ?_
  · rw [t 1 (by decide)]; simp; omega
  · rw [t 2 (by decide)]; simp; omega
  · have := t 3 (by decide); simp only [UInt64.add_assoc]; rw [show (2 : UInt64) + 1 = 3 from rfl, this]; simp; omega

/-- A chain of stack writes below the input region, over a memory agreeing with `t`. -/
macro "agree_tac " hag:term : tactic => `(tactic| (repeat (first
  | exact $hag
  | refine AgreeFrom.write64_left ?_ _ (by decide)
  | refine AgreeFrom.write32_left ?_ _ (by decide)
  | refine AgreeFrom.write8_left ?_ _ (by decide))))

/-! Reads of the input region pass through the build's stack writes. -/
section push
variable {e : SvmState} {p : UInt64}

theorem ag64 (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) : AgreeFrom inputStart (e.writeU64 p v) e :=
  (AgreeFrom.refl _ e).write64_left v hp
theorem ag32 (hp : p.toNat + 4 ≤ inputStart.toNat) (v : UInt32) : AgreeFrom inputStart (e.writeU32 p v) e :=
  (AgreeFrom.refl _ e).write32_left v hp
theorem ag8 (hp : p.toNat + 1 ≤ inputStart.toNat) (v : UInt8) : AgreeFrom inputStart (e.writeU8 p v) e :=
  (AgreeFrom.refl _ e).write8_left v (by omega)

theorem rd8_w64 {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) (k : UInt64)
    (hk : k.toNat ≤ 2 ^ 20) : (e.writeU64 p v).readU8 (c + k) = e.readU8 (c + k) :=
  readU8_agree (ag64 hp v) (inIn_add hc k hk).1
theorem rd8_w8 {c : UInt64} (hp : p.toNat + 1 ≤ inputStart.toNat) (v : UInt8) (hc : InInput c) (k : UInt64)
    (hk : k.toNat ≤ 2 ^ 20) : (e.writeU8 p v).readU8 (c + k) = e.readU8 (c + k) :=
  readU8_agree (ag8 hp v) (inIn_add hc k hk).1
theorem rd8_w32 {c : UInt64} (hp : p.toNat + 4 ≤ inputStart.toNat) (v : UInt32) (hc : InInput c) (k : UInt64)
    (hk : k.toNat ≤ 2 ^ 20) : (e.writeU32 p v).readU8 (c + k) = e.readU8 (c + k) :=
  readU8_agree (ag32 hp v) (inIn_add hc k hk).1
theorem rd8_w64' {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) :
    (e.writeU64 p v).readU8 c = e.readU8 c := readU8_agree (ag64 hp v) hc.1
theorem rd16_w64 {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) (k : UInt64)
    (hk : k.toNat ≤ 2 ^ 20) : (e.writeU64 p v).readU16 (c + k) = e.readU16 (c + k) :=
  readU16_agree (ag64 hp v) (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
theorem rd64_w64 {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) (k : UInt64)
    (hk : k.toNat ≤ 2 ^ 20) : (e.writeU64 p v).readU64 (c + k) = e.readU64 (c + k) :=
  readU64_agree (ag64 hp v) (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
theorem nextAcc_w64 {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) :
    nextAcc (e.writeU64 p v) c = nextAcc e c := nextAcc_agree (ag64 hp v) hc
theorem recorded_w64 {pool acc off : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hpl : InInput pool)
    (ha : InInput acc) (ho : off.toNat ≤ 256) :
    recorded (e.writeU64 p v) pool acc off = recorded e pool acc off := recorded_agree (ag64 hp v) hpl ha ho
theorem poolCheck_w64 {pool prog : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hpl : InInput pool)
    (hq : InInput prog) : poolCheck (e.writeU64 p v) pool prog = poolCheck e pool prog :=
  poolCheck_agree (ag64 hp v) hpl hq
theorem tokenProg_w64 {acc : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (ha : InInput acc) :
    tokenProg (e.writeU64 p v) acc = tokenProg e acc := tokenProg_agree (ag64 hp v) ha

end push

/-- Slots of the build's frame, read back through later writes (literal addresses). -/
theorem rdlit64 (s : SvmState) (a b v : UInt64) (h : a + 8 ≤ b ∨ b + 8 ≤ a) (ha : a ≤ 0xFFFFFFFFFFFFFFF7)
    (hb : b ≤ 0xFFFFFFFFFFFFFFF7) : (s.writeU64 a v).readU64 b = s.readU64 b := Kit.readU64_writeU64_disjoint s a b v h ha hb
theorem rdlit8 (s : SvmState) (a b : UInt64) (v : UInt8) (h : a < b ∨ b + 8 ≤ a) (hb : b ≤ 0xFFFFFFFFFFFFFFF7) :
    (s.writeU8 a v).readU64 b = s.readU64 b := Kit.readU64_writeU8_outside s a b v h hb
theorem rdlit32 (s : SvmState) (a b : UInt64) (v : UInt32) (h : a + 4 ≤ b ∨ b + 8 ≤ a) (ha : a ≤ 0xFFFFFFFFFFFFFFFB)
    (hb : b ≤ 0xFFFFFFFFFFFFFFF7) : (s.writeU32 a v).readU64 b = s.readU64 b :=
  Kit.readU64_writeU32_outside s a b v h ha hb

set_option hygiene false in
/-- One instruction of the build, its memory reads simplified. -/
macro "bstep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (rw [halts_iff] at h; simp (disch := first | decide | assumption)
  [step, set_apply, Src.get, alu64, load, store, jumpTaken, set_set_same, Kit.readU64_writeU64_same, rdlit64, rdlit8,
    rdlit32, rd8_w64, rd8_w64', rd8_w8, rd8_w32, rd16_w64, rd64_w64, Err.invalidArgument, Err.invalidInstructionData,
    Err.invalidAccountData, Err.insufficientFunds, Err.incorrectProgramId, Err.missingRequiredSignature,
    Err.uninitializedAccount, Err.illegalOwner, Err.arithmeticOverflow, $ts,*] at h))

/-- The source, run to its next step. -/
macro "sstep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp (config := { implicitDefEqProofs := false }) only
  [↓bind_apply, andThen_ok, andThen_err, SolanaM.require, SolanaM.pure, SolanaM.fail, Pure.pure, ite_true, ite_false,
    Bool.false_eq_true, decide_eq_true_eq, rawLoadU8, rawLoadU16, rawLoadU64, beq_iff_eq, ABI.nonDupMarker, $ts,*])

/-- `sstep`, at a hypothesis. -/
macro "sstep_at " x:ident : tactic => `(tactic| simp (config := { implicitDefEqProofs := false }) only
  [↓bind_apply, andThen_ok, andThen_err, SolanaM.require, SolanaM.pure, SolanaM.fail, Pure.pure, ite_true, ite_false,
    Bool.false_eq_true, decide_eq_true_eq, rawLoadU8, rawLoadU16, rawLoadU64, beq_iff_eq, ABI.nonDupMarker] at $x:ident)

theorem runEntry_fin (m : SolanaM Unit) (s : SvmState) (f : Frame) (o : Out) :
    (∃ e', Returns is f [] (m.runEntry s).1 e' o ∧ AgreeFrom inputStart e' (m.runEntry s).2) ↔ Fin f o (m s) := by
  unfold Fin SolanaM.runEntry; cases m s <;> rfl


end Spec.Amm
