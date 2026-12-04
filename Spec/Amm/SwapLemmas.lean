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

end Spec.Amm
