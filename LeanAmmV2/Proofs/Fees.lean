import LeanAmmV2.Fees

/-!
# The protocol's share of the fee, proven

`Fees.protocolRate` is the owner's rule (2026-12-12): the protocol's share, carved out of the pool's fee `f` (rates
of 10^9): `f/2` below 0.5%; 0.25% from 0.5% to 1%; above 1%, 0.25% plus a tenth of the fee above 1% (linear).
-/

namespace LeanAmmV2.Proofs

open LeanAmmV2.Fees

/-- The protocol's share, as a number. -/
theorem protocolRate_toNat (f : UInt64) :
    (protocolRate f).toNat =
      if f.toNat < 5000000 then f.toNat / 2
      else if f.toNat ≤ 10000000 then 2500000
      else 2500000 + (f.toNat - 10000000) / 10 := by
  unfold protocolRate
  have hb : protoBase.toNat = 2500000 := rfl
  have hh : protoHalf.toNat = 5000000 := rfl
  have hk : protoKnee.toNat = 10000000 := rfl
  by_cases h1 : f < protoHalf
  · have hn : f.toNat < 5000000 := hh ▸ UInt64.lt_iff_toNat_lt.mp h1
    rw [if_pos h1, if_pos hn, UInt64.toNat_div]; rfl
  · have hn : ¬ f.toNat < 5000000 := fun hn => h1 (UInt64.lt_iff_toNat_lt.mpr (hh ▸ hn))
    rw [if_neg h1, if_neg hn]
    by_cases h2 : f ≤ protoKnee
    · have hn2 : f.toNat ≤ 10000000 := hk ▸ UInt64.le_iff_toNat_le.mp h2
      rw [if_pos h2, if_pos hn2, hb]
    · have hn2 : ¬ f.toNat ≤ 10000000 := fun hn => h2 (UInt64.le_iff_toNat_le.mpr (hk ▸ hn))
      rw [if_neg h2, if_neg hn2]
      have hlt := f.toNat_lt
      have hge : protoKnee ≤ f := UInt64.le_iff_toNat_le.mpr (by omega)
      have hsub : (f - protoKnee).toNat = f.toNat - 10000000 := by rw [UInt64.toNat_sub_of_le _ _ hge, hk]
      have hdiv : ((f - protoKnee) / 10).toNat = (f.toNat - 10000000) / 10 := by rw [UInt64.toNat_div, hsub]; rfl
      rw [UInt64.toNat_add, hdiv, hb]
      omega

/-- The owner's examples, and the rule's corners: 1% → 0.25%, 2% → 0.35%, 1.5% → 0.30% (linear), 0.5% → 0.25%,
just below 0.5% → just below 0.25%, 0.1% → 0.05% (half), 0.05% → 0.025%, 10% → 1.15%. -/
theorem protocolRate_examples :
    protocolRate 10000000 = 2500000 ∧ protocolRate 20000000 = 3500000 ∧ protocolRate 15000000 = 3000000 ∧
    protocolRate 5000000 = 2500000 ∧ protocolRate 4999998 = 2499999 ∧ protocolRate 1000000 = 500000 ∧
    protocolRate 500000 = 250000 ∧ protocolRate 100000000 = 11500000 := by
  decide

/-- **Continuous at 0.5% and at 1%**: there the neighbouring rules give the same share (half of 0.5% is 0.25%; at 1%
the linear part adds nothing). -/
theorem protocolRate_meets :
    (protocolRate 5000000).toNat = 5000000 / 2 ∧ (protocolRate 10000000).toNat = 2500000 + (10000000 - 10000000) / 10 := by
  decide

/-- **No jumps anywhere**: raising the fee by one part in 10^9 raises the protocol's share by at most one part, and
never lowers it. -/
theorem protocolRate_step (f : UInt64) (h : f.toNat + 1 < 18446744073709551616) :
    (protocolRate f).toNat ≤ (protocolRate (f + 1)).toNat ∧ (protocolRate (f + 1)).toNat ≤ (protocolRate f).toNat + 1 := by
  have h1 : (f + 1).toNat = f.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  rw [protocolRate_toNat, protocolRate_toNat, h1]
  constructor <;> split <;> split <;> (try split) <;> (try split) <;> omega

/-- Monotone: a higher fee never gives the protocol a lower share. -/
theorem protocolRate_mono {a b : UInt64} (h : a.toNat ≤ b.toNat) : (protocolRate a).toNat ≤ (protocolRate b).toNat := by
  rw [protocolRate_toNat, protocolRate_toNat]
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- **Carved out**: the protocol's share is never more than the fee itself, so the LPs' part is never negative. -/
theorem protocolRate_le (f : UInt64) : (protocolRate f).toNat ≤ f.toNat := by
  rw [protocolRate_toNat]; split <;> (try split) <;> omega

/-- The fee a swap pays is at most 89%. -/
theorem lpRate_le (b v : UInt64) : (lpRate b v).toNat ≤ 890000000 := by
  unfold lpRate
  simp only
  by_cases h : b + v > maxLp
  · rw [if_pos h]; exact Nat.le_refl _
  · rw [if_neg h]
    exact Nat.le_of_not_lt (fun h' => h (UInt64.lt_iff_toNat_lt.mpr (by show 890000000 < _; omega)))

end LeanAmmV2.Proofs
