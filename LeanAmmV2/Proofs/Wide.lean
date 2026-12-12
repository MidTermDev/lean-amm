import LeanAmm.Verify
import LeanAmmV2.Program

/-!
# The 128-bit helpers, proven against `Nat`; what a position earns, and why positions cannot claim more than paid

The lemmas `u64_*`, `mul128_exact` and `divLoop_exact` are lean-svm's own proofs of its 128-bit split and long
division (`LeanSVM.Math`, Apache-2.0, private there), restated for `LeanAmmV2.Wide`'s copies of those functions.
-/

namespace LeanAmmV2.Proofs.Wide

open LeanAmmV2 LeanAmmV2.Wide

theorem u64_and_mask32_toNat (x : UInt64) :
    (x &&& 0xFFFFFFFF).toNat = x.toNat % 4294967296 := by
  have h : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and]
    change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  simpa using h

theorem u64_rsh32_toNat (x : UInt64) :
    (x >>> 32).toNat = x.toNat / 4294967296 := by
  rw [UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

theorem u64_rsh63_toNat (x : UInt64) :
    (x >>> 63).toNat = x.toNat / 9223372036854775808 := by
  rw [UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

theorem u64_lsh1_toNat (x : UInt64) :
    (x <<< 1).toNat = (x.toNat * 2) % 18446744073709551616 := by
  rw [UInt64.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]

theorem u64_lsh1_or_bit_toNat (x bit : UInt64) (hb : bit.toNat ≤ 1) :
    ((x <<< 1) + bit).toNat = (x.toNat * 2) % 18446744073709551616 + bit.toNat := by
  rw [UInt64.toNat_add, u64_lsh1_toNat]
  have : x.toNat * 2 % 18446744073709551616 ≤ 18446744073709551614 := by omega
  show (x.toNat * 2 % 18446744073709551616 + bit.toNat) % 18446744073709551616 = _
  omega

theorem mul_lt_2p64_of_lt_2p32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x * y < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)) (by decide)

theorem mul128_split (a b : UInt64) :
    let mask32 : UInt64 := 0xFFFFFFFF
    let aLo := a &&& mask32
    let aHi := a >>> 32
    let bLo := b &&& mask32
    let bHi := b >>> 32
    let p0 := aLo * bLo
    let p1 := aLo * bHi
    let p2 := aHi * bLo
    let p3 := aHi * bHi
    let mid := (p0 >>> 32) + (p1 &&& mask32) + (p2 &&& mask32)
    let lo := (p0 &&& mask32) + (mid <<< 32)
    let hi := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)
    hi.toNat * 18446744073709551616 + lo.toNat = a.toNat * b.toNat := by
  dsimp only
  let mask32 : UInt64 := 0xFFFFFFFF
  have haLo : (a &&& mask32).toNat = a.toNat % 2 ^ 32 := u64_and_mask32_toNat a
  have haHi : (a >>> 32).toNat = a.toNat / 2 ^ 32 := u64_rsh32_toNat a
  have hbLo : (b &&& mask32).toNat = b.toNat % 2 ^ 32 := u64_and_mask32_toNat b
  have hbHi : (b >>> 32).toNat = b.toNat / 2 ^ 32 := u64_rsh32_toNat b
  have haLt : a.toNat < 2 ^ 64 := a.toNat_lt
  have hbLt : b.toNat < 2 ^ 64 := b.toNat_lt
  have haHiLt : a.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hbHiLt : b.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have haLoLt : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hbLoLt : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let P0 : UInt64 := (a &&& mask32) * (b &&& mask32)
  let P1 : UInt64 := (a &&& mask32) * (b >>> 32)
  let P2 : UInt64 := (a >>> 32) * (b &&& mask32)
  let P3 : UInt64 := (a >>> 32) * (b >>> 32)
  have hp0 : P0.toNat = (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    show ((a &&& mask32) * (b &&& mask32)).toNat = _
    rw [UInt64.toNat_mul, haLo, hbLo, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haLoLt hbLoLt)]
  have hp1 : P1.toNat = (a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    show ((a &&& mask32) * (b >>> 32)).toNat = _
    rw [UInt64.toNat_mul, haLo, hbHi, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haLoLt hbHiLt)]
  have hp2 : P2.toNat = (a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    show ((a >>> 32) * (b &&& mask32)).toNat = _
    rw [UInt64.toNat_mul, haHi, hbLo, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haHiLt hbLoLt)]
  have hp3 : P3.toNat = (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    show ((a >>> 32) * (b >>> 32)).toNat = _
    rw [UInt64.toNat_mul, haHi, hbHi, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haHiLt hbHiLt)]
  have hP0lt : P0.toNat < 2 ^ 64 := P0.toNat_lt
  have hP1lt : P1.toNat < 2 ^ 64 := P1.toNat_lt
  have hP2lt : P2.toNat < 2 ^ 64 := P2.toNat_lt
  let MID : UInt64 := (P0 >>> 32) + (P1 &&& mask32) + (P2 &&& mask32)
  have hmid : MID.toNat = P0.toNat / 2 ^ 32 + P1.toNat % 2 ^ 32 + P2.toNat % 2 ^ 32 := by
    show ((P0 >>> 32) + (P1 &&& mask32) + (P2 &&& mask32)).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_add, u64_rsh32_toNat, u64_and_mask32_toNat, u64_and_mask32_toNat]
    have h1 : P0.toNat / 2 ^ 32 + P1.toNat % 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt]; omega
  have hlo : ((P0 &&& mask32) + (MID <<< 32)).toNat =
      P0.toNat % 2 ^ 32 + (MID.toNat % 2 ^ 32) * 2 ^ 32 := by
    have hshift : (MID <<< 32).toNat = (MID.toNat % 2 ^ 32) * 2 ^ 32 := by
      rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]
      conv => lhs; rw [show (18446744073709551616 : Nat) = 4294967296 * 4294967296 by decide]
      rw [Nat.mul_comm MID.toNat, Nat.mul_mod_mul_left, Nat.mul_comm]
    rw [UInt64.toNat_add, u64_and_mask32_toNat, hshift, Nat.mod_eq_of_lt]
    have h1 : P0.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2 : MID.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hhi : (P3 + (P1 >>> 32) + (P2 >>> 32) + (MID >>> 32)).toNat =
      P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 + MID.toNat / 2 ^ 32 := by
    have hP3b : P3.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
      rw [hp3]; exact Nat.mul_le_mul (Nat.le_pred_of_lt haHiLt) (Nat.le_pred_of_lt hbHiLt)
    have hP1m : P1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
      rw [hp1]; exact Nat.mul_le_mul (Nat.le_pred_of_lt haLoLt) (Nat.le_pred_of_lt hbHiLt)
    have hP2m : P2.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
      rw [hp2]; exact Nat.mul_le_mul (Nat.le_pred_of_lt haHiLt) (Nat.le_pred_of_lt hbLoLt)
    have hP1b : P1.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have hP2b : P2.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have hMIDb : MID.toNat / 2 ^ 32 ≤ 2 := by rw [hmid]; omega
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
        u64_rsh32_toNat, u64_rsh32_toNat, u64_rsh32_toNat]
    have s1 : P3.toNat + P1.toNat / 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt s1]
    have s2 : P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt s2, Nat.mod_eq_of_lt]; omega
  change (P3 + (P1 >>> 32) + (P2 >>> 32) + (MID >>> 32)).toNat * 18446744073709551616 +
      ((P0 &&& mask32) + (MID <<< 32)).toNat = a.toNat * b.toNat
  rw [hhi, hlo]
  have hab : a.toNat * b.toNat =
      P3.toNat * 18446744073709551616 + (P1.toNat + P2.toNat) * 4294967296 + P0.toNat := by
    have haD : a.toNat = (a.toNat / 2 ^ 32) * 2 ^ 32 + a.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' a.toNat (2 ^ 32)).symm
    have hbD : b.toNat = (b.toNat / 2 ^ 32) * 2 ^ 32 + b.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' b.toNat (2 ^ 32)).symm
    rw [hp0, hp1, hp2, hp3]
    conv => lhs; rw [haD, hbD]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have h1 : 2 ^ 32 * (b.toNat / 2 ^ 32 * 2 ^ 32) = (b.toNat / 2 ^ 32) * 18446744073709551616 := by
      rw [Nat.mul_comm (2 ^ 32), Nat.mul_assoc]
    have h2 : 2 ^ 32 * (b.toNat % 2 ^ 32) = (b.toNat % 2 ^ 32) * 2 ^ 32 := Nat.mul_comm _ _
    rw [h1, h2]
    simp only [← Nat.mul_assoc]
    omega
  rw [hab]
  have hP0d : P0.toNat = (P0.toNat / 4294967296) * 4294967296 + P0.toNat % 4294967296 :=
    (Nat.div_add_mod' P0.toNat 4294967296).symm
  have hP1d : P1.toNat = (P1.toNat / 4294967296) * 4294967296 + P1.toNat % 4294967296 :=
    (Nat.div_add_mod' P1.toNat 4294967296).symm
  have hP2d : P2.toNat = (P2.toNat / 4294967296) * 4294967296 + P2.toNat % 4294967296 :=
    (Nat.div_add_mod' P2.toNat 4294967296).symm
  have hMIDd : MID.toNat = (MID.toNat / 4294967296) * 4294967296 + MID.toNat % 4294967296 :=
    (Nat.div_add_mod' MID.toNat 4294967296).symm
  have hmid' : MID.toNat = P0.toNat / 4294967296 + P1.toNat % 4294967296 + P2.toNat % 4294967296 := hmid
  omega

theorem divLoop_exact :
    ∀ (n : Nat) (rem lo q denom steps : UInt64),
      steps.toNat = n →
      n ≤ 64 →
      0 < denom.toNat →
      rem.toNat < denom.toNat →
      q.toNat * 2 ^ n + (rem.toNat * 2 ^ n + lo.toNat / 2 ^ (64 - n)) / denom.toNat < 2 ^ 64 →
      (divLoop rem lo q denom steps).toNat =
        q.toNat * 2 ^ n + (rem.toNat * 2 ^ n + lo.toNat / 2 ^ (64 - n)) / denom.toNat := by
  intro n
  induction n with
  | zero =>
    intro rem lo q denom steps hn _ hd hrem _
    have h0 : steps = 0 := UInt64.toNat_inj.mp hn
    rw [divLoop]; simp only [h0, ↓reduceDIte]
    have hlo0 : lo.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt lo.toNat_lt
    have hrem0 : rem.toNat / denom.toNat = 0 := Nat.div_eq_of_lt hrem
    simp [hlo0, hrem0]
  | succ m ih =>
    intro rem lo q denom steps hn hle hd hrem hbound
    have hne : steps ≠ 0 := by intro h; rw [h] at hn; simp at hn
    rw [divLoop]; simp only [hne, ↓reduceDIte]
    have hsub : (steps - 1).toNat = m := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1, hn]; omega)), hn, h1]
      omega
    have htb : (lo >>> 63).toNat = lo.toNat / 2 ^ 63 := u64_rsh63_toNat lo
    have htbLe : (lo >>> 63).toNat ≤ 1 := by rw [htb]; have := lo.toNat_lt; omega
    have hlo1 : (lo <<< 1).toNat = (lo.toNat * 2) % 2 ^ 64 := u64_lsh1_toNat lo
    have hloSplit : lo.toNat / 2 ^ (64 - (m + 1)) =
        (lo >>> 63).toNat * 2 ^ m + (lo <<< 1).toNat / 2 ^ (64 - m) := by
      rw [htb, hlo1]
      have hpow : 64 - m = (63 - m) + 1 := by omega
      have hpow2 : 2 ^ 63 = 2 ^ m * 2 ^ (63 - m) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hlo_mod : (lo.toNat * 2) % 2 ^ 64 = 2 * (lo.toNat % 2 ^ 63) := by
        have h64 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
        rw [h64, Nat.mul_comm lo.toNat 2, Nat.mul_mod_mul_left]
      have h2eq : 2 ^ (63 - m + 1) = 2 * 2 ^ (63 - m) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hlo_mod, hpow, h2eq, Nat.mul_div_mul_left _ _ (by decide)]
      have hdiv : lo.toNat = (lo.toNat / 2 ^ 63) * 2 ^ 63 + lo.toNat % 2 ^ 63 :=
        (Nat.div_add_mod' lo.toNat (2 ^ 63)).symm
      have hsub1 : 64 - (m + 1) = 63 - m := by omega
      rw [hsub1]
      conv => lhs; rw [hdiv, hpow2, ← Nat.mul_assoc, Nat.add_comm]
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.add_comm, ← hpow2]
    have hrem1 : ((rem <<< 1) + (lo >>> 63)).toNat =
        (rem.toNat * 2) % 2 ^ 64 + (lo >>> 63).toNat := u64_lsh1_or_bit_toNat rem (lo >>> 63) htbLe
    have hrc : (rem >>> 63).toNat = rem.toNat / 2 ^ 63 := u64_rsh63_toNat rem
    have hremFullEq : rem.toNat * 2 ^ (m + 1) + lo.toNat / 2 ^ (64 - (m + 1)) =
        (2 * rem.toNat + (lo >>> 63).toNat) * 2 ^ m + (lo <<< 1).toNat / 2 ^ (64 - m) := by
      rw [hloSplit, Nat.pow_succ, Nat.add_mul]
      have h1 : rem.toNat * (2 ^ m * 2) = (2 * rem.toNat) * 2 ^ m := by
        rw [Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm rem.toNat 2]
      rw [h1, Nat.add_assoc]
    have hqBound : q.toNat * 2 < 2 ^ 64 := by
      have hpm : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have h1 : q.toNat * 2 ^ (m + 1) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbound
      have h2 : q.toNat * 2 ≤ q.toNat * (2 * 2 ^ m) := by
        rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2] at h1
      exact Nat.lt_of_le_of_lt h2 h1
    have hq1 : (q <<< 1).toNat = q.toNat * 2 := by
      rw [u64_lsh1_toNat, Nat.mod_eq_of_lt hqBound]
    have hq1Or : ((q <<< 1) + 1).toNat = q.toNat * 2 + 1 := by
      have h := u64_lsh1_or_bit_toNat q 1 (by decide)
      rw [Nat.mod_eq_of_lt hqBound] at h; exact h
    let rem1 : UInt64 := (rem <<< 1) + (lo >>> 63)
    let remFull : Nat := 2 * rem.toNat + (lo >>> 63).toNat
    by_cases hcond : ((rem >>> 63) != 0 || ((rem <<< 1) + (lo >>> 63)) >= denom) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have hge : denom.toNat ≤ remFull := by
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
        rcases hcond with hc | hg
        · have hne0 : (rem >>> 63).toNat ≠ 0 := fun h => hc (UInt64.toNat_inj.mp h)
          rw [hrc] at hne0
          have : denom.toNat < 2 ^ 64 := denom.toNat_lt
          omega
        · have hgle : denom.toNat ≤ rem1.toNat := UInt64.le_iff_toNat_le.mp hg
          change denom.toNat ≤ ((rem <<< 1) + (lo >>> 63)).toNat at hgle
          rw [hrem1] at hgle
          have : (rem.toNat * 2) % 2 ^ 64 ≤ rem.toNat * 2 := Nat.mod_le _ _
          omega
      have hsubRem : (rem1 - denom).toNat = remFull - denom.toNat := by
        by_cases hhi : rem.toNat < 2 ^ 63
        · have hrem1_eq : rem1.toNat = remFull := by
            show ((rem <<< 1) + (lo >>> 63)).toNat = 2 * rem.toNat + (lo >>> 63).toNat
            rw [hrem1, Nat.mod_eq_of_lt (by omega)]; omega
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hrem1_eq]
        · have hrem1_eq : rem1.toNat = remFull - 2 ^ 64 := by
            have : rem.toNat < 2 ^ 64 := rem.toNat_lt
            have hmod : (rem.toNat * 2) % 2 ^ 64 = rem.toNat * 2 - 2 ^ 64 := by omega
            show ((rem <<< 1) + (lo >>> 63)).toNat = _
            rw [hrem1, hmod]; omega
          have hlt : rem1.toNat < denom.toNat := by
            have : rem.toNat < denom.toNat := hrem
            have : denom.toNat < 2 ^ 64 := denom.toNat_lt
            omega
          have hwrap : (rem1 - denom).toNat = 2 ^ 64 + rem1.toNat - denom.toNat := by
            rw [UInt64.toNat_sub]
            have hsz : UInt64.size = 2 ^ 64 := rfl
            have : denom.toNat < 2 ^ 64 := denom.toNat_lt
            omega
          rw [hwrap, hrem1_eq]
          have : rem.toNat < 2 ^ 64 := rem.toNat_lt
          omega
      have hsubLt : (rem1 - denom).toNat < denom.toNat := by omega
      have hstepEq :
          ((q <<< 1) + 1).toNat * 2 ^ m +
            ((rem1 - denom).toNat * 2 ^ m + (lo <<< 1).toNat / 2 ^ (64 - m)) / denom.toNat =
          q.toNat * 2 ^ (m + 1) + (rem.toNat * 2 ^ (m + 1) + lo.toNat / 2 ^ (64 - (m + 1))) / denom.toNat := by
        rw [hq1Or, hsubRem, hremFullEq]
        have hadd : remFull * 2 ^ m + (lo <<< 1).toNat / 2 ^ (64 - m) =
            ((remFull - denom.toNat) * 2 ^ m + (lo <<< 1).toNat / 2 ^ (64 - m)) + 2 ^ m * denom.toNat := by
          have hmul : (remFull - denom.toNat) * 2 ^ m + denom.toNat * 2 ^ m = remFull * 2 ^ m := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hge]
          have hcomm : 2 ^ m * denom.toNat = denom.toNat * 2 ^ m := Nat.mul_comm _ _
          omega
        rw [hadd, Nat.add_mul_div_right _ _ hd, Nat.pow_succ, Nat.add_mul, Nat.one_mul]
        have hq2 : (q.toNat * 2) * 2 ^ m = q.toNat * (2 ^ m * 2) := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m)]
        omega
      rw [ih (rem1 - denom) (lo <<< 1) ((q <<< 1) + 1) denom (steps - 1) hsub (by omega) hd hsubLt (by rw [hstepEq]; exact hbound)]
      exact hstepEq
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      have hnot : (rem >>> 63) = 0 ∧ rem1.toNat < denom.toNat := by
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hcond
        exact ⟨Decidable.not_not.mp hcond.1, Nat.lt_of_not_ge (fun hle' => hcond.2 (UInt64.le_iff_toNat_le.mpr hle'))⟩
      have hhi : rem.toNat < 2 ^ 63 := by
        have h0 : (rem >>> 63).toNat = 0 := congrArg UInt64.toNat hnot.1
        rw [hrc] at h0; omega
      have hrem1_eq : rem1.toNat = remFull := by
        show ((rem <<< 1) + (lo >>> 63)).toNat = 2 * rem.toNat + (lo >>> 63).toNat
        rw [hrem1, Nat.mod_eq_of_lt (by omega)]; omega
      have hstepEq :
          (q <<< 1).toNat * 2 ^ m +
            (rem1.toNat * 2 ^ m + (lo <<< 1).toNat / 2 ^ (64 - m)) / denom.toNat =
          q.toNat * 2 ^ (m + 1) + (rem.toNat * 2 ^ (m + 1) + lo.toNat / 2 ^ (64 - (m + 1))) / denom.toNat := by
        rw [hq1, hrem1_eq, hremFullEq, Nat.pow_succ]
        have hq2 : (q.toNat * 2) * 2 ^ m = q.toNat * (2 ^ m * 2) := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m)]
        rw [hq2]
      rw [ih rem1 (lo <<< 1) (q <<< 1) denom (steps - 1) hsub (by omega) hd hnot.2 (by rw [hstepEq]; exact hbound)]
      exact hstepEq

/-! ## The helpers -/

/-- `mul128 a b` is the full product: `hi·2^64 + lo = a·b`. -/
theorem mul128_exact (a b : UInt64) :
    (mul128 a b).1.toNat * 18446744073709551616 + (mul128 a b).2.toNat = a.toNat * b.toNat := by
  have h := mul128_split a b
  unfold mul128
  dsimp only at h ⊢
  exact h

/-- `mulHi a b = ⌊a·b / 2^64⌋`. -/
theorem mulHi_toNat (a b : UInt64) : (mulHi a b).toNat = a.toNat * b.toNat / 18446744073709551616 := by
  unfold mulHi
  have h := mul128_exact a b
  have hl := (mul128 a b).2.toNat_lt
  omega

/-- `shlDiv x d = ⌊x·2^64 / d⌋` as `(hi, lo)`, for `d > 0`. -/
theorem shlDiv_exact (x d : UInt64) (hd : 0 < d.toNat) :
    (shlDiv x d).1.toNat * 18446744073709551616 + (shlDiv x d).2.toNat = x.toNat * 18446744073709551616 / d.toNat := by
  unfold shlDiv
  dsimp only
  have hq : (x / d).toNat = x.toNat / d.toNat := UInt64.toNat_div x d
  have hr : (x % d).toNat = x.toNat % d.toNat := UInt64.toNat_mod x d
  have hrem : (x % d).toNat < d.toNat := by rw [hr]; exact Nat.mod_lt _ hd
  have hbound : (0 : UInt64).toNat * 2 ^ 64 + ((x % d).toNat * 2 ^ 64 + (0 : UInt64).toNat / 2 ^ (64 - 64)) / d.toNat < 2 ^ 64 := by
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, Nat.zero_div, Nat.add_zero]
    exact (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm (2 ^ 64)]; exact Nat.mul_lt_mul_of_pos_right hrem (Nat.two_pow_pos 64))
  have hloop := divLoop_exact 64 (x % d) 0 0 d 64 rfl (Nat.le_refl _) hd hrem hbound
  rw [hloop, hq]
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, Nat.zero_div, Nat.add_zero]
  rw [hr]
  have hx : x.toNat = d.toNat * (x.toNat / d.toNat) + x.toNat % d.toNat := (Nat.div_add_mod _ _).symm
  have key : x.toNat * 2 ^ 64 / d.toNat = x.toNat / d.toNat * 2 ^ 64 + x.toNat % d.toNat * 2 ^ 64 / d.toNat := by
    conv => lhs; rw [hx]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_add_div hd]
  exact key.symm

/-- `add128` adds modulo 2^128. -/
theorem add128_exact (ahi alo bhi blo : UInt64) :
    (add128 ahi alo bhi blo).1.toNat * 18446744073709551616 + (add128 ahi alo bhi blo).2.toNat =
      (ahi.toNat * 18446744073709551616 + alo.toNat + (bhi.toNat * 18446744073709551616 + blo.toNat)) %
        340282366920938463463374607431768211456 := by
  unfold add128
  dsimp only
  have h1 := alo.toNat_lt; have h2 := blo.toNat_lt; have h3 := ahi.toNat_lt; have h4 := bhi.toNat_lt
  have hp : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hlo : (alo + blo).toNat = (alo.toNat + blo.toNat) % 18446744073709551616 := UInt64.toNat_add _ _
  by_cases hc : alo + blo < alo
  · have hcN := UInt64.lt_iff_toNat_lt.mp hc
    rw [if_pos hc, UInt64.toNat_add, UInt64.toNat_add, hlo]
    rw [hlo] at hcN
    have h1' : (1 : UInt64).toNat = 1 := rfl
    rw [h1']
    simp only [hp] at *
    omega
  · have hcN : ¬ (alo + blo).toNat < alo.toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
    rw [if_neg hc, UInt64.toNat_add, UInt64.toNat_add, hlo]
    rw [hlo] at hcN
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0]
    simp only [hp] at *
    omega

/-- `sub128` subtracts modulo 2^128. -/
theorem sub128_exact (ahi alo bhi blo : UInt64) :
    (sub128 ahi alo bhi blo).1.toNat * 18446744073709551616 + (sub128 ahi alo bhi blo).2.toNat =
      (ahi.toNat * 18446744073709551616 + alo.toNat + 340282366920938463463374607431768211456 -
        (bhi.toNat * 18446744073709551616 + blo.toNat)) % 340282366920938463463374607431768211456 := by
  unfold sub128
  dsimp only
  have h1 := alo.toNat_lt; have h2 := blo.toNat_lt; have h3 := ahi.toNat_lt; have h4 := bhi.toNat_lt
  have hp : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  by_cases hc : alo < blo
  · have hcN := UInt64.lt_iff_toNat_lt.mp hc
    rw [if_pos hc, UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_sub]
    have h1' : (1 : UInt64).toNat = 1 := rfl
    rw [h1']
    simp only [hp] at *
    omega
  · have hcN : ¬ alo.toNat < blo.toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
    rw [if_neg hc, UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_sub]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0]
    simp only [hp] at *
    omega

/-- What a position of liquidity `l` earned between its checkpoint and the accumulator now: `⌊l·Δ/2^64⌋` where `Δ`
is the accumulator's growth (modulo 2^128), or 2^64 − 1 if that does not fit. -/
theorem earned_toNat (hi lo ckHi ckLo l : UInt64) :
    (earned hi lo ckHi ckLo l).toNat =
      min 18446744073709551615 (((hi.toNat * 18446744073709551616 + lo.toNat + 340282366920938463463374607431768211456 -
        (ckHi.toNat * 18446744073709551616 + ckLo.toNat)) % 340282366920938463463374607431768211456) * l.toNat /
          18446744073709551616) := by
  unfold earned
  have hs := sub128_exact hi lo ckHi ckLo
  generalize sub128 hi lo ckHi ckLo = d at hs ⊢
  obtain ⟨dh, dl⟩ := d
  dsimp only at hs ⊢
  have hm := mul128_exact dh l
  generalize mul128 dh l = p at hm ⊢
  obtain ⟨ph, pl⟩ := p
  dsimp only at hm ⊢
  have hlow := mulHi_toNat dl l
  rw [← hs]
  have hdl := dl.toNat_lt; have hpl := pl.toNat_lt; have hph := ph.toNat_lt
  have hlowlt : (mulHi dl l).toNat < 18446744073709551616 := (mulHi dl l).toNat_lt
  -- (dh·2^64 + dl)·l / 2^64 = dh·l + ⌊dl·l / 2^64⌋ = ph·2^64 + pl + low
  have htot : (dh.toNat * 18446744073709551616 + dl.toNat) * l.toNat / 18446744073709551616 =
      ph.toNat * 18446744073709551616 + pl.toNat + (mulHi dl l).toNat := by
    have e : (dh.toNat * 18446744073709551616 + dl.toNat) * l.toNat =
        18446744073709551616 * (dh.toNat * l.toNat) + dl.toNat * l.toNat := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 18446744073709551616 l.toNat, ← Nat.mul_assoc,
        Nat.mul_comm (dh.toNat * l.toNat)]
    rw [e, Nat.mul_add_div (by decide : 18446744073709551616 > 0), hlow, ← hm]
  rw [htot]
  clear hs hm hlow htot
  have hsum : (pl + mulHi dl l).toNat = (pl.toNat + (mulHi dl l).toNat) % 18446744073709551616 := UInt64.toNat_add _ _
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 18446744073709551615 := rfl
  by_cases hc : ph != 0 || pl + mulHi dl l < pl
  · rw [if_pos hc, hmax]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    refine (Nat.min_eq_left ?_).symm
    rcases hc with h | h
    · have hpos : 1 ≤ ph.toNat := Nat.pos_of_ne_zero (fun h0 => h (UInt64.toNat_inj.mp (by rw [h0]; rfl)))
      have : 18446744073709551616 ≤ ph.toNat * 18446744073709551616 := Nat.le_mul_of_pos_left _ hpos
      omega
    · have := UInt64.lt_iff_toNat_lt.mp h
      rw [hsum] at this
      have hge : 18446744073709551616 ≤ pl.toNat + (mulHi dl l).toNat := by
        by_cases hlt : pl.toNat + (mulHi dl l).toNat < 18446744073709551616
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · omega
      omega
  · rw [if_neg hc]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Decidable.not_not] at hc
    obtain ⟨h0, hn⟩ := hc
    have hph0 : ph.toNat = 0 := by rw [h0]; rfl
    have hnN : ¬ (pl + mulHi dl l).toNat < pl.toNat := fun h => hn (UInt64.lt_iff_toNat_lt.mpr h)
    rw [hsum] at hnN ⊢
    have hlt : pl.toNat + (mulHi dl l).toNat < 18446744073709551616 := by
      by_cases hlt : pl.toNat + (mulHi dl l).toNat < 18446744073709551616
      · exact hlt
      · exfalso; apply hnN
        have h2 : (pl.toNat + (mulHi dl l).toNat) % 18446744073709551616 = pl.toNat + (mulHi dl l).toNat - 18446744073709551616 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2]; omega
    rw [Nat.mod_eq_of_lt hlt, hph0, Nat.zero_mul, Nat.zero_add, Nat.min_eq_right (by omega)]

/-! ## Positions cannot claim more than was paid in

Each swap's LP fee `F` raises the accumulator by `⌊F·2^64/L⌋`, `L` the pool's liquidity, the sum of the positions'.
What each position earns of it is `⌊l·Δ/2^64⌋`: summed over the positions, never more than `F`. (Between two of its
own settlements a position's liquidity does not change, so over many swaps the same bound holds swap by swap; the
program also refuses, in ClaimFees, to pay more than the LP fees it has credited and not paid: `pOwed`.) -/

theorem sum_div_le (xs : List Nat) (k : Nat) (hk : 0 < k) : (xs.map (· / k)).sum ≤ xs.sum / k := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : (a / k + t.sum / k) * k ≤ a + t.sum := by
      rw [Nat.add_mul]; exact Nat.add_le_add (Nat.div_mul_le_self a k) (Nat.div_mul_le_self _ k)
    have h2 : a / k + t.sum / k ≤ (a + t.sum) / k := (Nat.le_div_iff_mul_le hk).mpr h1
    omega

theorem sum_map_mul (ls : List Nat) (c : Nat) : (ls.map (· * c)).sum = ls.sum * c := by
  induction ls with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

/-- **What positions can claim of a fee is at most the fee.** -/
theorem distribute_le (ls : List Nat) (F : Nat) :
    (ls.map (fun l => l * (F * 18446744073709551616 / ls.sum) / 18446744073709551616)).sum ≤ F := by
  generalize hd : F * 18446744073709551616 / ls.sum = δ
  have h1 := sum_div_le (ls.map (· * δ)) 18446744073709551616 (by decide)
  rw [List.map_map, sum_map_mul] at h1
  have h2 : ls.sum * δ ≤ F * 18446744073709551616 := by rw [← hd, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have h3 : ls.sum * δ / 18446744073709551616 ≤ F := Nat.div_le_of_le_mul (by omega)
  have h4 : (ls.map ((· / 18446744073709551616) ∘ (· * δ))).sum = (ls.map (fun l => l * δ / 18446744073709551616)).sum := rfl
  omega

/-! ## The multiply-and-divide of the proven arithmetic -/

/-- `mulDivW a b d`, when defined, is `⌊a·b/d⌋`. -/
theorem mulDivW_spec (a b d : UInt64) (h : (mulDivW a b d).2 = true) :
    0 < d.toNat ∧ (mulDivW a b d).1.toNat = a.toNat * b.toNat / d.toNat := by
  have hm := mul128_exact a b
  unfold mulDivW at h ⊢
  generalize mul128 a b = p at hm h ⊢
  obtain ⟨hi, lo⟩ := p
  dsimp only at hm h ⊢
  by_cases hc : (d == 0 || hi >= d) = true
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h ⊢
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
    obtain ⟨hd0, hlt⟩ := hc
    have hd : 0 < d.toNat := Nat.pos_of_ne_zero (fun h0 => hd0 (UInt64.toNat_inj.mp (by rw [h0]; rfl)))
    have hltN : hi.toNat < d.toNat := Nat.lt_of_not_le (fun h' => hlt (UInt64.le_iff_toNat_le.mpr h'))
    refine ⟨hd, ?_⟩
    by_cases h0b : (hi == 0) = true
    · rw [if_pos h0b]
      have h0 : hi = 0 := beq_iff_eq.mp h0b
      have : hi.toNat = 0 := by rw [h0]; rfl
      rw [UInt64.toNat_div]; congr 1; omega
    · rw [if_neg h0b]
      have hb : (0 : UInt64).toNat * 2 ^ 64 + (hi.toNat * 2 ^ 64 + lo.toNat / 2 ^ (64 - 64)) / d.toNat < 2 ^ 64 := by
        simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.div_one]
        apply (Nat.div_lt_iff_lt_mul hd).mpr
        have := lo.toNat_lt
        have : (hi.toNat + 1) * 2 ^ 64 ≤ d.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hltN
        rw [Nat.mul_comm (2 ^ 64)]
        simp only [Nat.add_mul, Nat.one_mul] at this
        omega
      rw [divLoop_exact 64 hi lo 0 d 64 rfl (Nat.le_refl _) hd hltN hb]
      simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      rw [← hm]

/-- `mulDivCeilW a b d`, when defined, is `⌈a·b/d⌉`. -/
theorem mulDivCeilW_spec (a b d : UInt64) (h : (mulDivCeilW a b d).2 = true) :
    0 < d.toNat ∧ (mulDivCeilW a b d).1.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  have hfl := mulDivW_spec a b d
  have hm := mul128_exact a b
  unfold mulDivCeilW at h ⊢
  generalize mulDivW a b d = r at hfl h ⊢
  obtain ⟨q, ok⟩ := r
  dsimp only at hfl h ⊢
  have hq := mul128_exact q d
  generalize mul128 q d = pq at hq h ⊢
  obtain ⟨ph, pl⟩ := pq
  generalize mul128 a b = pab at hm h ⊢
  obtain ⟨hi, lo⟩ := pab
  dsimp only at hq hm h ⊢
  by_cases hok : ok = true
  · obtain ⟨hd, hqv⟩ := hfl hok
    rw [hok] at h ⊢
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at h ⊢
    refine ⟨hd, ?_⟩
    have hle : q.toNat * d.toNat ≤ a.toNat * b.toNat := by rw [hqv]; exact Nat.div_mul_le_self _ _
    have hlt : a.toNat * b.toNat < (q.toNat + 1) * d.toNat := by
      rw [hqv, Nat.add_mul, Nat.one_mul]
      have := Nat.div_add_mod (a.toNat * b.toNat) d.toNat
      have := Nat.mod_lt (a.toNat * b.toNat) hd
      rw [Nat.mul_comm (a.toNat * b.toNat / d.toNat)]
      omega
    have hpl := pl.toNat_lt; have hlo := lo.toNat_lt
    by_cases he : (ph == hi && pl == lo) = true
    · rw [if_pos he]
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨rfl, rfl⟩ := he
      -- q·d = a·b: the division is exact
      have hex : q.toNat * d.toNat = a.toNat * b.toNat := by omega
      rw [← hex, Nat.mul_comm q.toNat]
      have : d.toNat * q.toNat + d.toNat - 1 = d.toNat * q.toNat + (d.toNat - 1) := by omega
      rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega)]
      simp
    · rw [if_neg he] at h ⊢
      by_cases hmaxb : (q == 0xFFFFFFFFFFFFFFFF) = true
      · rw [if_pos hmaxb] at h; cases h
      · rw [if_neg hmaxb]
        have hmax : ¬ q = 0xFFFFFFFFFFFFFFFF := fun e => hmaxb (beq_iff_eq.mpr e)
        have hne : q.toNat * d.toNat ≠ a.toNat * b.toNat := by
          intro hx
          apply he
          have hphN : ph.toNat = hi.toNat := by omega
          have hplN : pl.toNat = lo.toNat := by omega
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨UInt64.toNat_inj.mp hphN, UInt64.toNat_inj.mp hplN⟩
        have hqlt : q.toNat < 18446744073709551615 := by
          have := q.toNat_lt
          have : q.toNat ≠ 18446744073709551615 := fun h0 => hmax (UInt64.toNat_inj.mp (by rw [h0]; rfl))
          omega
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
        simp only [UInt64.toNat_one]
        -- ⌈a·b/d⌉ = q + 1 since q·d < a·b < (q+1)·d
        apply Nat.le_antisymm
        · apply (Nat.le_div_iff_mul_le hd).mpr; rw [Nat.add_mul, Nat.one_mul]; omega
        · apply Nat.lt_succ_iff.mp
          apply (Nat.div_lt_iff_lt_mul hd).mpr
          rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.add_mul, Nat.one_mul] at *
          omega
  · have hf : ok = false := by simpa using hok
    rw [hf] at h; simp at h

end LeanAmmV2.Proofs.Wide

namespace LeanAmmV2.Proofs

open LeanSVM LeanAmmV2

theorem mulDiv_ok {a b d q : UInt64} {s s' : SvmState} (h : mulDiv a b d s = .ok q s') :
    s' = s ∧ 0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat := by
  unfold mulDiv at h
  generalize hw : Wide.mulDivW a b d = r at h
  obtain ⟨q0, ok⟩ := r
  obtain ⟨_, s1, h1, k1⟩ := LeanAmm.Verify.bind_ok h
  obtain ⟨hok, rfl⟩ := LeanAmm.Verify.require_ok h1
  obtain ⟨rfl, rfl⟩ := LeanAmm.Verify.pure_ok k1
  have := Wide.mulDivW_spec a b d (by rw [hw]; exact hok)
  rw [hw] at this
  exact ⟨rfl, this⟩

theorem mulDivCeil_ok {a b d q : UInt64} {s s' : SvmState} (h : mulDivCeil a b d s = .ok q s') :
    s' = s ∧ 0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  unfold mulDivCeil at h
  generalize hw : Wide.mulDivCeilW a b d = r at h
  obtain ⟨q0, ok⟩ := r
  obtain ⟨_, s1, h1, k1⟩ := LeanAmm.Verify.bind_ok h
  obtain ⟨hok, rfl⟩ := LeanAmm.Verify.require_ok h1
  obtain ⟨rfl, rfl⟩ := LeanAmm.Verify.pure_ok k1
  have := Wide.mulDivCeilW_spec a b d (by rw [hw]; exact hok)
  rw [hw] at this
  exact ⟨rfl, this⟩

end LeanAmmV2.Proofs
