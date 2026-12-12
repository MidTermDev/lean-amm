import LeanAmmV2.Program

/-!
# Locks are permanent; price adjustment only with all the liquidity

Of the functions the program computes these with (`lockStep`, `vestStep`, `adjustOk`, and the check
`dl ≤ unlocked` in RemoveLiquidity, which is all RemoveLiquidity takes from):

* a lock only moves unlocked liquidity into locked liquidity, never the other way, and a position's liquidity
  locked for ever only grows; vesting only moves vesting liquidity to unlocked, and does not see liquidity locked for
  ever (it is not one of its arguments);
* an adjustment is allowed only when the adjuster's position has all of the pool's liquidity and none of it is
  locked: given that the positions' liquidity sums to the pool's (the bookkeeping invariant every instruction keeps,
  checked after every step of the tests' random run), every other position has none.
-/

namespace LeanAmmV2.Proofs

open LeanAmmV2

/-- A lock that is allowed takes what it locks from the unlocked liquidity alone, adds `permAdd` to the liquidity
locked for ever, and keeps the position's total. -/
theorem lockStep_ok {u p v pa ve : UInt64} {u' p' v' : UInt64} (h : lockStep u p v pa ve = (true, u', p', v')) :
    p'.toNat = p.toNat + pa.toNat ∧ v'.toNat = v.toNat + ve.toNat ∧ u'.toNat + pa.toNat + ve.toNat = u.toNat ∧
    0 < pa.toNat + ve.toNat ∧ (ve.toNat = 0 ∨ v.toNat = 0) := by
  unfold lockStep at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hok, rfl, rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  have t1 := UInt64.le_iff_toNat_le.mp h1
  have t3 := UInt64.le_iff_toNat_le.mp h3
  have t5 := UInt64.le_iff_toNat_le.mp h5
  have t6 := UInt64.le_iff_toNat_le.mp h6
  have t2 := UInt64.lt_iff_toNat_lt.mp h2
  rw [UInt64.toNat_add] at t1 t2 t3 t5 t6
  have := pa.toNat_lt; have := ve.toNat_lt; have := p.toNat_lt; have := v.toNat_lt; have := u.toNat_lt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [UInt64.toNat_add]; omega
  · rw [UInt64.toNat_add]; omega
  · rw [UInt64.toNat_sub_of_le _ _ h3, UInt64.toNat_add]; simp at t2 ⊢; omega
  · simp at t2; omega
  · rcases h4 with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl

/-- Liquidity locked for ever is never unlocked: no lock lowers it (`lockStep_ok`), vesting does not touch it, and
RemoveLiquidity takes only `dl ≤ unlocked`. Here, of vesting: it moves from vesting to unlocked only, keeping the
sum, and never releases more than is vesting. -/
theorem vestStep_keeps {v u d r d' v' u' : UInt64} (hsum : u.toNat + v.toNat < 2 ^ 64)
    (h : vestStep v u d r = (d', v', u')) :
    v'.toNat ≤ v.toNat ∧ u'.toNat + v'.toNat = u.toNat + v.toNat := by
  unfold vestStep at h
  by_cases hr : r ≤ d
  · rw [if_pos hr] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    omega
  · rw [if_neg hr] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    have hstep : (if r - d < v then r - d else v).toNat ≤ v.toNat := by
      split
      · rename_i hl; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hl)
      · exact Nat.le_refl _
    have hle : (if r - d < v then r - d else v) ≤ v := UInt64.le_iff_toNat_le.mpr hstep
    rw [UInt64.toNat_sub_of_le _ _ hle, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- An adjustment is allowed only on a pool opened adjustable, with nothing locked in the pool or the position, and
the position's unlocked liquidity equal to the pool's. -/
theorem adjustOk_spec {flag : UInt8} {pp qp qv qu liq : UInt64} (h : adjustOk flag pp qp qv qu liq = true) :
    flag = 1 ∧ pp = 0 ∧ qp = 0 ∧ qv = 0 ∧ qu = liq := by
  unfold adjustOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **No other LP can lose to an adjustment.** If the positions' liquidity (the adjuster's `qu + qp + qv`, everyone
else's `others`) sums to the pool's `liq`, an adjustment that is allowed finds every other position with no
liquidity: a share of zero in the reserves before and after, whatever the adjustment does to them. (Fees already
earned are counted by the accumulators, which Adjust does not write.) -/
theorem List.eq_zero_of_mem_of_sum_eq_zero {l : List Nat} (h : l.sum = 0) {x : Nat} (hx : x ∈ l) : x = 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.sum_cons] at h
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · exact ih (by omega) hm

theorem adjust_no_other_liquidity {flag : UInt8} {pp qp qv qu liq : UInt64} (others : List Nat)
    (hsum : qu.toNat + qp.toNat + qv.toNat + others.sum = liq.toNat) (h : adjustOk flag pp qp qv qu liq = true) :
    ∀ x ∈ others, x = 0 := by
  obtain ⟨_, _, rfl, rfl, rfl⟩ := adjustOk_spec h
  have hz : others.sum = 0 := by simp at hsum; omega
  intro x hx
  exact List.eq_zero_of_mem_of_sum_eq_zero hz hx

end LeanAmmV2.Proofs
