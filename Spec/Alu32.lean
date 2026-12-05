import Spec.Sbpf
set_option linter.unusedSimpArgs false

namespace Spec
open LeanSVM

theorem toNat_and32 (a : UInt64) : (a &&& 0xFFFFFFFF).toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem xor_top (y : Nat) (hy : y < 2 ^ 32) :
    y ^^^ 2 ^ 31 = (if y < 2 ^ 31 then y + 2 ^ 31 else y - 2 ^ 31) := by
  have e1 := Nat.div_add_mod (y ^^^ 2 ^ 31) (2 ^ 31)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.pow_div (by decide) (by decide), Nat.mod_self, Nat.xor_zero,
    Nat.sub_self, Nat.pow_zero] at e1
  have hq : y / 2 ^ 31 < 2 := by omega
  have := Nat.div_add_mod y (2 ^ 31)
  rcases (show y / 2 ^ 31 = 0 ∨ y / 2 ^ 31 = 1 by omega) with h | h <;> rw [h] at e1 <;> simp only [Nat.reducePow, Nat.zero_xor, Nat.xor_self, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at e1 this ⊢ <;> split <;> simp_all <;> omega

theorem toUInt64_and32 (x : UInt32) : x.toUInt64 &&& 0xFFFFFFFF = x.toUInt64 := by
  apply UInt64.toNat_inj.mp; rw [toNat_and32]; simp

theorem sext32_and (x : UInt64) : sext32 x &&& 0xFFFFFFFF = x &&& 0xFFFFFFFF := by
  apply UInt64.toNat_inj.mp
  rw [toNat_and32, toNat_and32]
  unfold sext32
  rw [UInt64.toNat_sub, UInt64.toNat_xor, toNat_and32]
  have hx := x.toNat_lt
  have h31 : (0x80000000 : UInt64).toNat = 2 ^ 31 := rfl
  rw [h31, xor_top _ (Nat.mod_lt _ (by decide))]
  split <;> omega


theorem and32_mod (a : UInt64) : a &&& 0xFFFFFFFF = a % 4294967296 := by
  apply UInt64.toNat_inj.mp; rw [toNat_and32, UInt64.toNat_mod]; rfl

theorem mod32_mod32 (a : UInt64) : a % 4294967296 % 4294967296 = a % 4294967296 := by
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_mod]

theorem sext32_mod (a : UInt64) : sext32 a % 4294967296 = a % 4294967296 := by
  rw [← and32_mod, sext32_and, and32_mod]

/-- `add32` then `mov32`, as the source's `UInt32` sum widened (its simp normal form). -/
theorem alu32_add (z : UInt64) (a b : UInt32) :
    alu32 0xb0 z (alu32 0x0 a.toUInt64 b.toUInt64) = (a.toUInt64 + b.toUInt64) % 4294967296 := by
  unfold alu32
  simp only [toUInt64_and32, show ((0xb0 : UInt64) == 0x00) = false from rfl, show ((0x00 : UInt64) == 0x00) = true from rfl]
  simp [and32_mod, sext32_mod, mod32_mod32]

theorem alu32_mul (z : UInt64) (a b : UInt32) :
    alu32 0xb0 z (alu32 0x20 a.toUInt64 b.toUInt64) = a.toUInt64 * b.toUInt64 % 4294967296 := by
  unfold alu32
  simp only [toUInt64_and32]
  simp [and32_mod, sext32_mod, mod32_mod32]

end Spec
