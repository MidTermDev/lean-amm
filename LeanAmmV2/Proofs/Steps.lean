import LeanAmmV2.Proofs.Wide

/-!
# What a swap, an add and a remove compute, proven of the program's own functions

`swapIn`, `swapOut`, `addStep` and `removeStep` are the functions the program's instructions work their amounts out
with (`LeanAmmV2.Program`); these theorems step through them as lean-svm runs them (its `SolanaM`), with the
program's own proven multiply-and-divide (`LeanAmm.Verify` has the stepping lemmas). Whenever one succeeds:

* **the trader pays exactly the pool's fee** (`swapIn_ok`, `swapOut_ok`): ⌈amount·fee/10^9⌉ of the amount it is taken
  from, rounded up, and is priced on the rest; **the protocol's share is carved out of it**: ⌈amount·proto/10^9⌉,
  never more than the fee; the LPs get the rest (less the compounding share, which goes into the reserve);
* **the books balance to the unit**: the input side's reserve plus the fees it keeps grows by exactly what arrived;
  the output side's reserve shrinks by exactly what is paid out plus the fees it keeps. So what a vault holds beyond
  what the pool owes from it (reserve + LP fees owed + protocol fees) never changes in a swap;
* **the curve never loses value**: the product of the effective reserves does not fall, and the real reserve paid
  from is never emptied;
* an add pays for its liquidity, rounded up, never more than arrived (`addStep_ok`); a remove pays at most its share,
  rounded down (`removeStep_ok`).
-/

namespace LeanAmmV2.Proofs

open LeanSVM LeanSVM.Math LeanAmm.Verify LeanAmmV2

/-- `(a + x) · (b − ⌊x·b/(a+x)⌋) ≥ a · b`: a constant-product payout keeps the product. -/
theorem cp_keeps (a b x : Nat) : (a + x) * (b - x * b / (a + x)) ≥ a * b := by
  by_cases hz : a + x = 0
  · have : a = 0 := by omega
    subst this; simp
  · have hmul : x * b / (a + x) * (a + x) ≤ x * b := Nat.div_mul_le_self (x * b) (a + x)
    generalize x * b / (a + x) = o at hmul
    rw [Nat.mul_sub_left_distrib]
    have : (a + x) * o ≤ x * b := by rw [Nat.mul_comm]; exact hmul
    have : (a + x) * b = a * b + x * b := Nat.add_mul a x b
    omega

theorem cp_lt (a b x : Nat) (ha : 0 < a) (hb : 0 < b) : x * b / (a + x) < b := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < a + x)).mpr
  have : 0 < a * b := Nat.mul_pos ha hb
  have : b * (a + x) = a * b + x * b := by rw [Nat.mul_comm, Nat.add_mul]
  omega

abbrev den : Nat := 1000000000

/-- A swap with the fee taken from the input. -/
theorem swapIn_ok (resIn resOut effIn effOut netIn fee proto comp : UInt64) (s s' : SvmState)
    (out newIn newOut lpC pf : UInt64) (hcomp : comp.toNat ≤ 10000)
    (h : swapIn resIn resOut effIn effOut netIn fee proto comp s = .ok (out, newIn, newOut, lpC, pf) s') :
    ∃ T : Nat,
    -- the trader pays exactly the pool's fee, rounded up, and is priced on the rest
    T = (netIn.toNat * fee.toNat + den - 1) / den ∧ T < netIn.toNat ∧
    out.toNat = (netIn.toNat - T) * effOut.toNat / (effIn.toNat + (netIn.toNat - T)) ∧
    -- the protocol's share is carved out of it: ⌈netIn·proto⌉ ≤ T, the LPs get the rest (less compounding)
    pf.toNat = (netIn.toNat * proto.toNat + den - 1) / den ∧ pf.toNat ≤ T ∧ lpC.toNat ≤ T - pf.toNat ∧
    -- the books: the input side keeps exactly what arrived; the output side pays exactly `out`
    newIn.toNat + lpC.toNat + pf.toNat = resIn.toNat + netIn.toNat ∧
    newOut.toNat + out.toNat = resOut.toNat ∧
    0 < out.toNat ∧ out.toNat < resOut.toNat ∧
    -- the curve: the effective reserves' product does not fall
    (effIn.toNat + (newIn.toNat - resIn.toNat)) * (effOut.toNat - out.toNat) ≥ effIn.toNat * effOut.toNat := by
  unfold swapIn at h
  obtain ⟨tot, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, _, htot⟩ := mulDivCeil_ok h1
  obtain ⟨pf', s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, _, hpf⟩ := mulDivCeil_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hlt, rfl⟩ := require_ok h3
  obtain ⟨sum, s5, h5, k5⟩ := bind_ok k3
  obtain ⟨hsum, rfl⟩ := checkedAdd64_ok h5
  obtain ⟨o, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨rfl, _, ho⟩ := mulDiv_ok h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hout, rfl⟩ := require_ok h7
  obtain ⟨c, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨rfl, _, hc⟩ := mulDiv_ok h8
  obtain ⟨ni, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hni, rfl⟩ := checkedAdd64_ok h9
  obtain ⟨hpure, rfl⟩ := pure_ok k9
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpure
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hlt hout
  obtain ⟨hpt, htn⟩ := hlt
  have hptN := UInt64.le_iff_toNat_le.mp hpt
  have htnN := UInt64.lt_iff_toNat_lt.mp htn
  obtain ⟨hpos, hlt2⟩ := hout
  have hposN := UInt64.lt_iff_toNat_lt.mp hpos
  have hlt2N := UInt64.lt_iff_toNat_lt.mp hlt2
  have hx : (netIn - tot).toNat = netIn.toNat - tot.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt htn)
  have hlf : (tot - pf').toNat = tot.toNat - pf'.toNat := UInt64.toNat_sub_of_le _ _ hpt
  have hcleN : c.toNat ≤ (tot - pf').toNat := by
    rw [hc]
    exact Nat.div_le_of_le_mul (by have h10 : (10000 : UInt64).toNat = 10000 := rfl; rw [h10, Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ hcomp)
  rw [hlf] at hcleN
  have hxc : (netIn - tot + c).toNat = netIn.toNat - tot.toNat + c.toNat := by
    rw [UInt64.toNat_add, hx]; have := netIn.toNat_lt; apply Nat.mod_eq_of_lt; omega
  have hlpc : (tot - pf' - c).toNat = tot.toNat - pf'.toNat - c.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hlf]; exact hcleN)), hlf]
  have hno : (resOut - o).toNat = resOut.toNat - o.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt2)
  rw [hxc] at hni
  rw [hx] at hsum
  have hden : Fees.den.toNat = den := rfl
  rw [hden] at htot hpf
  rw [hx, hsum] at ho
  refine ⟨tot.toNat, htot, htnN, ho, hpf, hptN, ?_, ?_, ?_, hposN, hlt2N, ?_⟩
  · rw [hlpc]; omega
  · rw [hlpc, hni]; omega
  · rw [hno]; omega
  · rw [hni, ho]
    have hk := cp_keeps effIn.toNat effOut.toNat (netIn.toNat - tot.toNat)
    have hm : (effIn.toNat + (netIn.toNat - tot.toNat)) * (effOut.toNat - (netIn.toNat - tot.toNat) * effOut.toNat /
        (effIn.toNat + (netIn.toNat - tot.toNat))) ≤ (effIn.toNat + (resIn.toNat + (netIn.toNat - tot.toNat + c.toNat) - resIn.toNat)) *
        (effOut.toNat - (netIn.toNat - tot.toNat) * effOut.toNat / (effIn.toNat + (netIn.toNat - tot.toNat))) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- A swap with the fee taken from the output. -/
theorem swapOut_ok (resIn resOut effIn effOut netIn fee proto comp : UInt64) (s s' : SvmState)
    (out newIn newOut lpC pf : UInt64) (hcomp : comp.toNat ≤ 10000)
    (h : swapOut resIn resOut effIn effOut netIn fee proto comp s = .ok (out, newIn, newOut, lpC, pf) s') :
    ∃ gross T : Nat,
    -- the curve's output, and the trader pays exactly the pool's fee of it, rounded up
    gross = netIn.toNat * effOut.toNat / (effIn.toNat + netIn.toNat) ∧
    T = (gross * fee.toNat + den - 1) / den ∧ out.toNat = gross - T ∧ T < gross ∧
    -- the protocol's share is carved out of it
    pf.toNat = (gross * proto.toNat + den - 1) / den ∧ pf.toNat ≤ T ∧ lpC.toNat ≤ T - pf.toNat ∧
    -- the books: the input side keeps what arrived; the output side pays `out` and keeps the fees
    newIn.toNat = resIn.toNat + netIn.toNat ∧
    newOut.toNat + out.toNat + lpC.toNat + pf.toNat = resOut.toNat ∧
    0 < gross ∧ gross < resOut.toNat ∧
    -- the curve: the product of the effective reserves does not fall
    (effIn.toNat + netIn.toNat) * (effOut.toNat - (resOut.toNat - newOut.toNat)) ≥ effIn.toNat * effOut.toNat := by
  unfold swapOut at h
  obtain ⟨sum, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hsum, rfl⟩ := checkedAdd64_ok h1
  obtain ⟨g, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, _, hg⟩ := mulDiv_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hgr, rfl⟩ := require_ok h3
  obtain ⟨tot, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨rfl, _, htot⟩ := mulDivCeil_ok h4
  obtain ⟨pf', s5, h5, k5⟩ := bind_ok k4
  obtain ⟨rfl, _, hpf⟩ := mulDivCeil_ok h5
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k5
  obtain ⟨hlt, rfl⟩ := require_ok h7
  obtain ⟨c, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨rfl, _, hc⟩ := mulDiv_ok h8
  obtain ⟨ni, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hni, rfl⟩ := checkedAdd64_ok h9
  obtain ⟨hpure, rfl⟩ := pure_ok k9
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpure
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hgr hlt
  obtain ⟨hgpos, hglt⟩ := hgr
  obtain ⟨hpt, htg⟩ := hlt
  have hgposN := UInt64.lt_iff_toNat_lt.mp hgpos
  have hgltN := UInt64.lt_iff_toNat_lt.mp hglt
  have hptN := UInt64.le_iff_toNat_le.mp hpt
  have htgN := UInt64.lt_iff_toNat_lt.mp htg
  have hlf : (tot - pf').toNat = tot.toNat - pf'.toNat := UInt64.toNat_sub_of_le _ _ hpt
  have hcleN : c.toNat ≤ (tot - pf').toNat := by
    rw [hc]
    exact Nat.div_le_of_le_mul (by have h10 : (10000 : UInt64).toNat = 10000 := rfl; rw [h10, Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ hcomp)
  rw [hlf] at hcleN
  have hgf : (g - tot).toNat = g.toNat - tot.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt htg)
  have hlpc : (tot - pf' - c).toNat = tot.toNat - pf'.toNat - c.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hlf]; exact hcleN)), hlf]
  have hrg : (resOut - g).toNat = resOut.toNat - g.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hglt)
  have hno : (resOut - g + c).toNat = resOut.toNat - g.toNat + c.toNat := by
    rw [UInt64.toNat_add, hrg]; have := resOut.toNat_lt; apply Nat.mod_eq_of_lt; omega
  have hden : Fees.den.toNat = den := rfl
  rw [hden] at htot hpf
  rw [hsum] at hg
  refine ⟨g.toNat, tot.toNat, hg, htot, hgf, htgN, hpf, hptN, ?_, hni, ?_, hgposN, hgltN, ?_⟩
  · rw [hlpc]; omega
  · rw [hno, hgf, hlpc]; omega
  · rw [hno]
    have hk := cp_keeps effIn.toNat effOut.toNat netIn.toNat
    rw [← hg] at hk
    have hm : (effIn.toNat + netIn.toNat) * (effOut.toNat - g.toNat) ≤
        (effIn.toNat + netIn.toNat) * (effOut.toNat - (resOut.toNat - (resOut.toNat - g.toNat + c.toNat))) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- An add: liquidity `dl` (at least `minL`, more than 0), each side paying `⌈dl·res/liq⌉`, never above what arrived;
what each unit of liquidity is backed by does not fall (`pay·liq ≥ dl·res`). -/
theorem addStep_ok (nA nB resA resB liq minL : UInt64) (s s' : SvmState) (dl payA payB : UInt64)
    (h : addStep nA nB resA resB liq minL s = .ok (dl, payA, payB) s') :
    0 < dl.toNat ∧ minL.toNat ≤ dl.toNat ∧ payA.toNat ≤ nA.toNat ∧ payB.toNat ≤ nB.toNat ∧
    payA.toNat = (dl.toNat * resA.toNat + liq.toNat - 1) / liq.toNat ∧
    payB.toNat = (dl.toNat * resB.toNat + liq.toNat - 1) / liq.toNat ∧
    payA.toNat * liq.toNat ≥ dl.toNat * resA.toNat ∧ payB.toNat * liq.toNat ≥ dl.toNat * resB.toNat := by
  unfold addStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hl, rfl⟩ := require_ok h1
  obtain ⟨sA, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨sB, s3, h3, k3⟩ := bind_ok k2
  have share_ok : ∀ (n r : UInt64) (t t' : SvmState) (x : UInt64), shareOf n liq r t = .ok x t' → t' = t := by
    intro n r t t' x hs
    unfold shareOf at hs
    split at hs
    · exact (mulDiv_ok hs).1
    · exact (pure_ok hs).2
  obtain rfl := share_ok _ _ _ _ _ h2
  obtain rfl := share_ok _ _ _ _ _ h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hd, rfl⟩ := require_ok h4
  obtain ⟨pa, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨rfl, hliq, hpa⟩ := mulDivCeil_ok h5
  obtain ⟨pb, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨rfl, _, hpb⟩ := mulDivCeil_ok h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hle, rfl⟩ := require_ok h7
  obtain ⟨hpure, rfl⟩ := pure_ok k7
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨rfl, rfl, rfl⟩ := hpure
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hd hle
  obtain ⟨hd0, hdm⟩ := hd
  obtain ⟨hla, hlb⟩ := hle
  have ceil_ge : ∀ a l : Nat, 0 < l → (a + l - 1) / l * l ≥ a := by
    intro a l hl
    have := Nat.div_add_mod (a + l - 1) l
    have := Nat.mod_lt (a + l - 1) hl
    have : (a + l - 1) / l * l = l * ((a + l - 1) / l) := Nat.mul_comm _ _
    omega
  refine ⟨UInt64.lt_iff_toNat_lt.mp hd0, UInt64.le_iff_toNat_le.mp hdm, UInt64.le_iff_toNat_le.mp hla,
    UInt64.le_iff_toNat_le.mp hlb, hpa, hpb, ?_, ?_⟩
  · rw [hpa]; exact ceil_ge _ _ hliq
  · rw [hpb]; exact ceil_ge _ _ hliq

/-- A remove: `dl` of `liq` liquidity takes `⌊dl·res/liq⌋` of each reserve: never more than its share, never more
than the reserve. -/
theorem removeStep_ok (dl resA resB liq minA minB : UInt64) (s s' : SvmState) (outA outB : UInt64)
    (h : removeStep dl resA resB liq minA minB s = .ok (outA, outB) s') :
    outA.toNat = dl.toNat * resA.toNat / liq.toNat ∧ outB.toNat = dl.toNat * resB.toNat / liq.toNat ∧
    outA.toNat ≤ resA.toNat ∧ outB.toNat ≤ resB.toNat ∧ minA.toNat ≤ outA.toNat ∧ minB.toNat ≤ outB.toNat ∧
    outA.toNat * liq.toNat ≤ dl.toNat * resA.toNat ∧ outB.toNat * liq.toNat ≤ dl.toNat * resB.toNat := by
  unfold removeStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hd, rfl⟩ := require_ok h1
  obtain ⟨a, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, hl, ha⟩ := mulDiv_ok h2
  obtain ⟨b, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨rfl, _, hb⟩ := mulDiv_ok h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hm, rfl⟩ := require_ok h4
  obtain ⟨hpure, rfl⟩ := pure_ok k4
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨rfl, rfl⟩ := hpure
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hd hm
  have hdl := UInt64.le_iff_toNat_le.mp hd.2
  have share : ∀ r : Nat, dl.toNat * r / liq.toNat ≤ r := fun r =>
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right r hdl)
  refine ⟨ha, hb, ha ▸ share _, hb ▸ share _, UInt64.le_iff_toNat_le.mp hm.1, UInt64.le_iff_toNat_le.mp hm.2, ?_, ?_⟩
  · rw [ha]; exact Nat.div_mul_le_self _ _
  · rw [hb]; exact Nat.div_mul_le_self _ _

end LeanAmmV2.Proofs
