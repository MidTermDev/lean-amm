import Spec.Lemmas

/-!
# The input as the runtime lays it out

`Refines` speaks of every memory. Some builds agree with their source only on inputs the runtime could lay out:
lean-svm may load the instruction data after it has stored into an account's data, which is the source's order only
if the two do not overlap. `InputLaidOut` is what such a proof assumes, and it holds for every input the runtime
serializes: the first account is not a duplicate, every cursor of lean-svm's account walk lies in the input region
(well below the top of memory), and every account's data is at most 10 MiB (Solana's limit).

`ix_above`: the instruction data (where the walk ends) then lies past the first account's data.
-/

namespace Spec
open LeanSVM

/-- In the input region, with room to spare. -/
def InRegion (a : UInt64) : Prop := 0x400000000 ≤ a.toNat ∧ a.toNat + 2 ^ 24 < 2 ^ 64

def InputLaidOut (s : SvmState) : Prop :=
  s.readU8 0x400000008 = 0xFF ∧ ∀ k ≤ (s.readU64 0x400000000).toNat,
    InRegion (skipV s 0x400000008 k) ∧
    (k < (s.readU64 0x400000000).toNat → s.readU8 (skipV s 0x400000008 k) = 0xFF →
      (s.readU64 (skipV s 0x400000008 k + 80)).toNat ≤ 10485760)

theorem mask8 (n : Nat) (hn : n < 2 ^ 64) : n &&& (2 ^ 64 - 8) = n / 2 ^ 3 * 2 ^ 3 := by
  have h1 : (2 ^ 64 - 8 : Nat) = (2 ^ 61 - 1) * 2 ^ 3 := by decide
  rw [h1]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mul_two_pow,
    Nat.testBit_div_two_pow]
  by_cases h : 3 ≤ j
  · simp only [h, decide_true, Bool.true_and, Nat.sub_add_cancel h]
    by_cases hj : j - 3 < 61
    · simp [hj]
    · simp only [hj, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · simp [h]

/-- A non-duplicate account's entry: its data and the space after it lie below the next cursor. -/
theorem next_gap {s : SvmState} {x : UInt64} (hx : InRegion x) (hd : s.readU8 x = 0xFF)
    (hl : (s.readU64 (x + 80)).toNat ≤ 10485760) :
    x.toNat + (s.readU64 (x + 80)).toNat + 10336 ≤ (nextAcc s x).toNat := by
  unfold nextAcc
  simp only [hd, ite_true]
  generalize s.readU64 (x + 80) = L at *
  obtain ⟨h1, h2⟩ := hx
  have hL : (L + 10343).toNat = L.toNat + 10343 := by rw [UInt64.toNat_add]; simp; omega
  have hm : ((L + 10343) &&& 0xFFFFFFFFFFFFFFF8).toNat = (L.toNat + 10343) / 2 ^ 3 * 2 ^ 3 := by
    rw [UInt64.toNat_and, hL, show (0xFFFFFFFFFFFFFFF8 : UInt64).toNat = 2 ^ 64 - 8 by decide]
    exact mask8 _ (by omega)
  rw [UInt64.toNat_add, hm]
  have := Nat.div_mul_le_self (L.toNat + 10343) (2 ^ 3)
  have := Nat.lt_div_mul_add (a := L.toNat + 10343) (b := 2 ^ 3) (by decide)
  omega

theorem next_ge {s : SvmState} {x : UInt64} (hx : InRegion x)
    (hl : s.readU8 x = 0xFF → (s.readU64 (x + 80)).toNat ≤ 10485760) : x.toNat + 8 ≤ (nextAcc s x).toNat := by
  by_cases hd : s.readU8 x = 0xFF
  · have := next_gap hx hd (hl hd); omega
  · unfold nextAcc; simp only [hd, ite_false]
    have := hx.2; rw [UInt64.toNat_add]; simp; omega

theorem skipV_succ' (s : SvmState) : ∀ (k : Nat) (c : UInt64), skipV s c (k + 1) = nextAcc s (skipV s c k)
  | 0, _ => rfl
  | k + 1, c => skipV_succ' s k (nextAcc s c)

theorem skipV_add (s : SvmState) : ∀ (j m : Nat) (c : UInt64), skipV s (skipV s c j) m = skipV s c (j + m)
  | 0, m, c => by simp [skipV]
  | j + 1, m, c => by rw [Nat.add_right_comm]; exact skipV_add s j m (nextAcc s c)

/-- Every cursor after the first account lies past its data. -/
theorem walk_above {s : SvmState} (hP : InputLaidOut s) : ∀ k, 1 ≤ k → k ≤ (s.readU64 0x400000000).toNat →
    0x400000060 + (s.readU64 0x400000058).toNat ≤ (skipV s 0x400000008 k).toNat := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk
    rw [skipV_succ']
    have hr := hP.2 k (by omega)
    by_cases h0 : k = 0
    · subst h0
      have := next_gap (s := s) (x := 0x400000008) hr.1 hP.1 (hr.2 (by omega) hP.1)
      simp only [skipV] at this ⊢
      have e : (0x400000008 : UInt64).toNat = 0x400000008 := rfl
      have e2 : (0x400000008 + 80 : UInt64) = 0x400000058 := rfl
      rw [e, e2] at this; omega
    · have := ih (by omega) (by omega)
      have := next_ge hr.1 (hr.2 (by omega))
      omega

/-- The walk ended at `w` (from the cursor `c` after `j ≥ 1` accounts): `w` lies past the first account's data. -/
theorem ix_above {s : SvmState} (hP : InputLaidOut s) {j m : Nat} {c w : UInt64}
    (hc : skipV s 0x400000008 j = c) (hw : skipV s c m = w) (hjm : j + m = (s.readU64 0x400000000).toNat)
    (hj : 1 ≤ j) : 0x400000060 + (s.readU64 0x400000058).toNat ≤ w.toNat ∧ InRegion w := by
  subst hc hw; rw [skipV_add]
  exact ⟨walk_above hP _ (by omega) (by omega), (hP.2 _ (by omega)).1⟩

end Spec
