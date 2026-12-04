import Spec.Halts

/-!
# Lemmas for proofs that a build refines its source

lean-svm's account walk as a value (`nextAcc`, `skipV`, with `skipAccounts_eq'`), and the facts about bytes
and sums that symbolic runs of the two sides need to meet.
-/

namespace Spec
open LeanSVM

/-- The account after the one at `c` (lean-svm's `nextCursor`), as a value. -/
def nextAcc (s : SvmState) (c : Ptr) : Ptr :=
  if s.readU8 c = 0xFF then ((s.readU64 (c + 80) + 10343) &&& 0xFFFFFFFFFFFFFFF8) + c else c + 8

/-- `skipAccounts`, as a value. -/
def skipV (s : SvmState) (c : Ptr) : Nat → Ptr
  | 0 => c
  | n + 1 => skipV s (nextAcc s c) n

theorem u8_toUInt64_eq (x : UInt8) (k : Nat) (hk : k < 256) : x.toUInt64 = UInt64.ofNat k ↔ x = UInt8.ofNat k := by
  constructor
  · intro h
    apply UInt8.toNat_inj.mp
    have := congrArg UInt64.toNat h
    simp at this
    simp; omega
  · intro h; subst h; apply UInt64.toNat_inj.mp; simp; omega

@[simp] theorem toU64_eq_zero (x : UInt8) : x.toUInt64 = 0 ↔ x = 0 := by
  constructor <;> intro h
  · apply UInt8.toNat_inj.mp; have := congrArg UInt64.toNat h; simpa using this
  · subst h; rfl

@[simp] theorem toU64_eq_one (x : UInt8) : x.toUInt64 = 1 ↔ x = 1 := by
  have := u8_toUInt64_eq x 1 (by decide); simpa using this
@[simp] theorem toU64_eq_two (x : UInt8) : x.toUInt64 = 2 ↔ x = 2 := by
  have := u8_toUInt64_eq x 2 (by decide); simpa using this
@[simp] theorem toU64_eq_three (x : UInt8) : x.toUInt64 = 3 ↔ x = 3 := by
  have := u8_toUInt64_eq x 3 (by decide); simpa using this

theorem nextCursor_eq (s : SvmState) (c : Ptr) : AccountView.nextCursor c s = .ok (nextAcc s c) s := by
  unfold AccountView.nextCursor nextAcc
  by_cases h : s.readU8 c = 0xFF <;> simp [h, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU8, rawLoadU64,
    ABI.nonDupMarker, ABI.accDataLenOffset, ABI.accStrideRoundAdd, ABI.align8Mask, UInt64.add_comm]

theorem skipAccounts_eq (s : SvmState) : ∀ (n : Nat) (c r : UInt64), r.toNat = n →
    Input.skipAccounts c r s = .ok (skipV s c n) s := by
  intro n
  induction n with
  | zero =>
    intro c r hr
    have : r = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    subst this; rw [Input.skipAccounts]; simp [skipV, Pure.pure, SolanaM.pure]
  | succ n ih =>
    intro c r hr
    have hne : r ≠ 0 := by intro h; subst h; simp at hr
    rw [Input.skipAccounts]
    simp only [hne, dite_false, Bind.bind, SolanaM.bind, nextCursor_eq, skipV]
    apply ih
    rw [UInt64.toNat_sub_of_le]
    · simp; omega
    · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)


theorem skipAccounts_eq' (s : SvmState) (c r : UInt64) : Input.skipAccounts c r s = .ok (skipV s c r.toNat) s :=
  skipAccounts_eq s _ c r rfl

theorem fold_lits (n m : Nat) (x : UInt64) :
    (no_index (OfNat.ofNat n : UInt64)) + ((no_index (OfNat.ofNat m : UInt64)) + x) =
      ((OfNat.ofNat n : UInt64) + OfNat.ofNat m) + x := (UInt64.add_assoc _ _ _).symm

end Spec
