import Spec.Lemmas

/-!
# Reads past writes, by the numbers

`Far x k a m`: the `k` bytes from `x` and the `m` bytes from `a` do not overlap (as naturals, neither range
wrapping). A read of the first past a write to the second then sees the memory before the write. Stated on
naturals so that `omega` settles the condition from facts such as `ix_above`'s.
-/

set_option linter.unusedSimpArgs false

namespace Spec
open LeanSVM

def Far (x : UInt64) (k : Nat) (a : UInt64) (m : Nat) : Prop :=
  (x.toNat + k ≤ a.toNat ∨ a.toNat + m ≤ x.toNat) ∧ x.toNat + k ≤ 2 ^ 64 ∧ a.toNat + m ≤ 2 ^ 64

theorem far_ne {x a : UInt64} {k m : Nat} (h : Far x k a m) {i j : Nat} (hi : i < k) (hj : j < m) :
    x + UInt64.ofNat i ≠ a + UInt64.ofNat j := by
  intro e
  have := congrArg UInt64.toNat e
  obtain ⟨h1, h2, h3⟩ := h
  rw [UInt64.toNat_add, UInt64.toNat_add] at this
  simp only [UInt64.toNat_ofNat'] at this
  have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  have : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
  omega

theorem mem_w8_ne (s : SvmState) (a y : UInt64) (v : UInt8) (h : y ≠ a) : (s.writeU8 a v).mem y = s.mem y := by
  simp [SvmState.writeU8, h]

theorem mem_w16_far (s : SvmState) (a y : UInt64) (v : UInt16) (h : ∀ j < 2, y ≠ a + UInt64.ofNat j) :
    (s.writeU16 a v).mem y = s.mem y := by
  have h0 : y ≠ a + 0 := h 0 (by decide)
  have h1 : y ≠ a + 1 := h 1 (by decide)
  have h0' : y ≠ a := by simpa using h0
  simp [SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc, h0', h0, h1]

theorem mem_w32_far (s : SvmState) (a y : UInt64) (v : UInt32) (h : ∀ j < 4, y ≠ a + UInt64.ofNat j) :
    (s.writeU32 a v).mem y = s.mem y := by
  have h0 : y ≠ a + 0 := h 0 (by decide)
  have h1 : y ≠ a + 1 := h 1 (by decide)
  have h2 : y ≠ a + 2 := h 2 (by decide)
  have h3 : y ≠ a + 3 := h 3 (by decide)
  have h0' : y ≠ a := by simpa using h0
  simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc, h0', h0, h1, h2, h3]

theorem mem_w64_far (s : SvmState) (a y : UInt64) (v : UInt64) (h : ∀ j < 8, y ≠ a + UInt64.ofNat j) :
    (s.writeU64 a v).mem y = s.mem y := by
  have h0 : y ≠ a + 0 := h 0 (by decide)
  have h1 : y ≠ a + 1 := h 1 (by decide)
  have h2 : y ≠ a + 2 := h 2 (by decide)
  have h3 : y ≠ a + 3 := h 3 (by decide)
  have h4 : y ≠ a + 4 := h 4 (by decide)
  have h5 : y ≠ a + 5 := h 5 (by decide)
  have h6 : y ≠ a + 6 := h 6 (by decide)
  have h7 : y ≠ a + 7 := h 7 (by decide)
  have h0' : y ≠ a := by simpa using h0
  simp [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc, h0', h0, h1, h2, h3, h4, h5, h6, h7]

theorem read8_congr {s s' : SvmState} {x : UInt64} (h : ∀ i < 1, s'.mem (x + UInt64.ofNat i) = s.mem (x + UInt64.ofNat i)) :
    s'.readU8 x = s.readU8 x := by
  simpa [SvmState.readU8] using h 0 (by decide)

theorem read16_congr {s s' : SvmState} {x : UInt64} (h : ∀ i < 2, s'.mem (x + UInt64.ofNat i) = s.mem (x + UInt64.ofNat i)) :
    s'.readU16 x = s.readU16 x := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  rw [show (UInt64.ofNat 0) = 0 from rfl, UInt64.add_zero] at h0
  simp only [SvmState.readU16, h0]; rw [show (UInt64.ofNat 1) = 1 from rfl] at h1; rw [h1]

theorem read32_congr {s s' : SvmState} {x : UInt64} (h : ∀ i < 4, s'.mem (x + UInt64.ofNat i) = s.mem (x + UInt64.ofNat i)) :
    s'.readU32 x = s.readU32 x := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  rw [show (UInt64.ofNat 0) = 0 from rfl, UInt64.add_zero] at h0
  rw [show (UInt64.ofNat 1) = 1 from rfl] at h1; rw [show (UInt64.ofNat 2) = 2 from rfl] at h2
  rw [show (UInt64.ofNat 3) = 3 from rfl] at h3
  simp only [SvmState.readU32, h0, h1, h2, h3]

theorem read64_congr {s s' : SvmState} {x : UInt64} (h : ∀ i < 8, s'.mem (x + UInt64.ofNat i) = s.mem (x + UInt64.ofNat i)) :
    s'.readU64 x = s.readU64 x := by
  have lo : s'.readU32 x = s.readU32 x := read32_congr fun i hi => h i (by omega)
  have hi : s'.readU32 (x + 4) = s.readU32 (x + 4) := read32_congr fun i hi => by
    have := h (4 + i) (by omega)
    rwa [UInt64.ofNat_add, ← UInt64.add_assoc] at this
  simp only [SvmState.readU64, lo, hi]

theorem r8_w8_far {s : SvmState} {x a : UInt64} {v : UInt8} (h : Far x 1 a 1) :
    (s.writeU8 a v).readU8 x = s.readU8 x :=
  read8_congr fun _ hi => mem_w8_ne _ _ _ _ (by simpa using far_ne h hi (j := 0) (by decide))

theorem r8_w16_far {s : SvmState} {x a : UInt64} {v : UInt16} (h : Far x 1 a 2) :
    (s.writeU16 a v).readU8 x = s.readU8 x :=
  read8_congr fun _ hi => mem_w16_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r8_w32_far {s : SvmState} {x a : UInt64} {v : UInt32} (h : Far x 1 a 4) :
    (s.writeU32 a v).readU8 x = s.readU8 x :=
  read8_congr fun _ hi => mem_w32_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r8_w64_far {s : SvmState} {x a : UInt64} {v : UInt64} (h : Far x 1 a 8) :
    (s.writeU64 a v).readU8 x = s.readU8 x :=
  read8_congr fun _ hi => mem_w64_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r16_w8_far {s : SvmState} {x a : UInt64} {v : UInt8} (h : Far x 2 a 1) :
    (s.writeU8 a v).readU16 x = s.readU16 x :=
  read16_congr fun _ hi => mem_w8_ne _ _ _ _ (by simpa using far_ne h hi (j := 0) (by decide))

theorem r16_w16_far {s : SvmState} {x a : UInt64} {v : UInt16} (h : Far x 2 a 2) :
    (s.writeU16 a v).readU16 x = s.readU16 x :=
  read16_congr fun _ hi => mem_w16_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r16_w32_far {s : SvmState} {x a : UInt64} {v : UInt32} (h : Far x 2 a 4) :
    (s.writeU32 a v).readU16 x = s.readU16 x :=
  read16_congr fun _ hi => mem_w32_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r16_w64_far {s : SvmState} {x a : UInt64} {v : UInt64} (h : Far x 2 a 8) :
    (s.writeU64 a v).readU16 x = s.readU16 x :=
  read16_congr fun _ hi => mem_w64_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r32_w8_far {s : SvmState} {x a : UInt64} {v : UInt8} (h : Far x 4 a 1) :
    (s.writeU8 a v).readU32 x = s.readU32 x :=
  read32_congr fun _ hi => mem_w8_ne _ _ _ _ (by simpa using far_ne h hi (j := 0) (by decide))

theorem r32_w16_far {s : SvmState} {x a : UInt64} {v : UInt16} (h : Far x 4 a 2) :
    (s.writeU16 a v).readU32 x = s.readU32 x :=
  read32_congr fun _ hi => mem_w16_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r32_w32_far {s : SvmState} {x a : UInt64} {v : UInt32} (h : Far x 4 a 4) :
    (s.writeU32 a v).readU32 x = s.readU32 x :=
  read32_congr fun _ hi => mem_w32_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r32_w64_far {s : SvmState} {x a : UInt64} {v : UInt64} (h : Far x 4 a 8) :
    (s.writeU64 a v).readU32 x = s.readU32 x :=
  read32_congr fun _ hi => mem_w64_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r64_w8_far {s : SvmState} {x a : UInt64} {v : UInt8} (h : Far x 8 a 1) :
    (s.writeU8 a v).readU64 x = s.readU64 x :=
  read64_congr fun _ hi => mem_w8_ne _ _ _ _ (by simpa using far_ne h hi (j := 0) (by decide))

theorem r64_w16_far {s : SvmState} {x a : UInt64} {v : UInt16} (h : Far x 8 a 2) :
    (s.writeU16 a v).readU64 x = s.readU64 x :=
  read64_congr fun _ hi => mem_w16_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r64_w32_far {s : SvmState} {x a : UInt64} {v : UInt32} (h : Far x 8 a 4) :
    (s.writeU32 a v).readU64 x = s.readU64 x :=
  read64_congr fun _ hi => mem_w32_far _ _ _ _ fun _ hj => far_ne h hi hj

theorem r64_w64_far {s : SvmState} {x a : UInt64} {v : UInt64} (h : Far x 8 a 8) :
    (s.writeU64 a v).readU64 x = s.readU64 x :=
  read64_congr fun _ hi => mem_w64_far _ _ _ _ fun _ hj => far_ne h hi hj

end Spec
