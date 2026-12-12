import LeanAmmV2.Fees

/-!
# The protocol fee formula, proven

`Fees.protocolRate` is the owner's rule, read as linear: 0.25% on any pool, plus 0.1% for every 1% of LP fee above
1%. Rates are parts in 10^9.
-/

namespace LeanAmmV2.Proofs

open LeanAmmV2.Fees

/-- The protocol fee rate, as a number: 2,500,000 (0.25%) up to an LP fee of 10,000,000 (1%), then a tenth of the LP
fee above 1% more (rounded down: below a part in 10^9). -/
theorem protocolRate_toNat (lp : UInt64) :
    (protocolRate lp).toNat = if lp.toNat ≤ 10000000 then 2500000 else 2500000 + (lp.toNat - 10000000) / 10 := by
  unfold protocolRate
  have hb : protoBase.toNat = 2500000 := rfl
  have hk : protoKnee.toNat = 10000000 := rfl
  by_cases h : lp ≤ protoKnee
  · have hn : lp.toNat ≤ 10000000 := hk ▸ UInt64.le_iff_toNat_le.mp h
    simp only [h, hn, if_true, hb]
  · have hn : ¬ lp.toNat ≤ 10000000 := fun hn => h (UInt64.le_iff_toNat_le.mpr (hk ▸ hn))
    simp only [h, hn, ite_false]
    have hlt := lp.toNat_lt
    have hge : protoKnee ≤ lp := UInt64.le_iff_toNat_le.mpr (by omega)
    have hsub : (lp - protoKnee).toNat = lp.toNat - 10000000 := by rw [UInt64.toNat_sub_of_le _ _ hge, hk]
    have hdiv : ((lp - protoKnee) / 10).toNat = (lp.toNat - 10000000) / 10 := by rw [UInt64.toNat_div, hsub]; rfl
    rw [UInt64.toNat_add, hdiv, hb]
    omega

/-- The owner's examples: 1% → 0.25%, 2% → 0.35%; and the linear reading's 1.5% → 0.30%. Below 1%, still 0.25%. -/
theorem protocolRate_examples :
    protocolRate 10000000 = 2500000 ∧ protocolRate 20000000 = 3500000 ∧ protocolRate 15000000 = 3000000 ∧
    protocolRate 0 = 2500000 ∧ protocolRate 5000000 = 2500000 ∧ protocolRate 100000000 = 11500000 := by
  decide

/-- At least 0.25%, whatever the LP fee ("no matter what"). -/
theorem protocolRate_ge (lp : UInt64) : 2500000 ≤ (protocolRate lp).toNat := by
  rw [protocolRate_toNat]; split <;> omega

/-- A higher LP fee never pays a lower protocol fee. -/
theorem protocolRate_mono {a b : UInt64} (h : a.toNat ≤ b.toNat) : (protocolRate a).toNat ≤ (protocolRate b).toNat := by
  rw [protocolRate_toNat, protocolRate_toNat]
  split <;> split <;> omega

/-- The LP fee a swap pays is at most 89%. -/
theorem lpRate_le (b v : UInt64) : (lpRate b v).toNat ≤ 890000000 := by
  unfold lpRate
  simp only
  by_cases h : b + v > maxLp
  · rw [if_pos h]; exact Nat.le_refl _
  · rw [if_neg h]
    exact Nat.le_of_not_lt (fun h' => h (UInt64.lt_iff_toNat_lt.mpr (by show 890000000 < _; omega)))

/-- LP fee and protocol fee together stay below 98.06%: a swap always leaves the trader something to receive. -/
theorem total_fee_le (lp : UInt64) (h : lp.toNat ≤ 890000000) : lp.toNat + (protocolRate lp).toNat ≤ 980500000 := by
  rw [protocolRate_toNat]; split <;> omega

end LeanAmmV2.Proofs
