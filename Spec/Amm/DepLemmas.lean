import Spec.Amm.WLemmas
import Spec.Amm.MulDivCeil
import Spec.Amm.Isqrt
import Spec.Amm.CheckMint

/-!
# The source's signed mint, as a deposit uses it

`tmts_facts`: lean-svm's `tokenMintToSigned` lays out its 96 bytes (the three accounts, then the seeds) and calls
`cpiExecMT`; the seeds lie as `seedView_layout` reads them, 8 bytes below the frame (`b + 8` is the frame).
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

theorem tmts_src (tp mint dst pda amt : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8) (t : SvmState) :
    CPI.tokenMintToSigned tp mint dst pda amt tag key bump t =
      Kit.cpiExecMT tp (t.stackSp - 96) amt (t.stackSp - 96 + 80)
        (((((((((((((({ t with stackSp := t.stackSp - 96 } : SvmState).writeU64 (t.stackSp - 96 + 0) mint).writeU64
          (t.stackSp - 96 + 8) dst).writeU64 (t.stackSp - 96 + 16) pda).writeU32
          (t.stackSp - 96 + 24 + 0) tag).writeU8 (t.stackSp - 96 + 24 + 4) bump).writeU64
          (t.stackSp - 96 + 32 + 0) (t.stackSp - 96 + 24)).writeU64 (t.stackSp - 96 + 32 + 8) 4).writeU64
          (t.stackSp - 96 + 32 + 16) key).writeU64 (t.stackSp - 96 + 32 + 24) 32).writeU64 (t.stackSp - 96 + 32 + 32)
          (t.stackSp - 96 + 24 + 4)).writeU64 (t.stackSp - 96 + 32 + 40) 1).writeU64 (t.stackSp - 96 + 80 + 0)
          (t.stackSp - 96 + 32)).writeU64 (t.stackSp - 96 + 80 + 8) 3) := by
  rw [Kit.tokenMintToSigned_eq]
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, stackAlloc, rawStackAlloc, storeU64, storeU32,
    storeU8, rawStoreU64, rawStoreU32, rawStoreU8, andThen_ok, UInt64.reduceAdd, UInt64.reduceAnd]

/-- The source's signed mint: its frame from `b + 8` (accounts, then the seeds as `seedView_layout` reads them from
`b`), then `cpiExecMT`. -/
theorem tmts_facts (tp mint dst pda amt : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8)
    (t : SvmState) (hsp : 1024 ≤ t.stackSp.toNat) (hsp' : t.stackSp.toNat ≤ inputStart.toNat) :
    ∃ S2 : SvmState, CPI.tokenMintToSigned tp mint dst pda amt tag key bump t =
      Kit.cpiExecMT tp (t.stackSp - 104 + 8) amt (t.stackSp - 104 + 88) S2 ∧
      S2.cpiHandler = t.cpiHandler ∧ S2.stackSp = t.stackSp - 104 + 8 ∧ AgreeFrom inputStart S2 t ∧
      S2.readU64 (t.stackSp - 104 + 8) = mint ∧ S2.readU64 (t.stackSp - 104 + 16) = dst ∧
      S2.readU64 (t.stackSp - 104 + 24) = pda ∧
      memReadU64 S2.mem (t.stackSp - 104 + 88) = t.stackSp - 104 + 40 ∧ memReadU64 S2.mem (t.stackSp - 104 + 96) = 3 ∧
      memReadU64 S2.mem (t.stackSp - 104 + 40) = t.stackSp - 104 + 32 ∧ memReadU64 S2.mem (t.stackSp - 104 + 48) = 4 ∧
      memReadU64 S2.mem (t.stackSp - 104 + 56) = key ∧ memReadU64 S2.mem (t.stackSp - 104 + 64) = 32 ∧
      memReadU64 S2.mem (t.stackSp - 104 + 72) = t.stackSp - 104 + 36 ∧ memReadU64 S2.mem (t.stackSp - 104 + 80) = 1 ∧
      S2.mem (t.stackSp - 104 + 32) = tag.toUInt8 ∧ S2.mem (t.stackSp - 104 + 33) = (tag >>> 8).toUInt8 ∧
      S2.mem (t.stackSp - 104 + 34) = (tag >>> 16).toUInt8 ∧ S2.mem (t.stackSp - 104 + 35) = (tag >>> 24).toUInt8 ∧
      S2.mem (t.stackSp - 104 + 36) = bump := by
  have hinN : inputStart.toNat = 17179869184 := rfl
  have e96 : t.stackSp - 96 = t.stackSp - 104 + 8 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), UInt64.toNat_add,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hs := tmts_src tp mint dst pda amt tag key bump t
  rw [e96] at hs
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at hs
  refine ⟨_, hs, ?_⟩
  have hbN : (t.stackSp - 104).toNat + 104 = t.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hin := inputStart.toNat_lt
  clear hs
  generalize t.stackSp - 104 = b at *
  have hb : b.toNat + 4096 < 2 ^ 64 := by omega
  try simp only [UInt64.add_assoc, UInt64.reduceAdd]
  have wb := Kit.mem_writeU32_bytes
    (((({ t with stackSp := b + 8 } : SvmState).writeU64 (b + 8) mint).writeU64 (b + 16) dst).writeU64 (b + 24) pda)
    (b + 32) tag
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at wb
  obtain ⟨w0, w1, w2, w3⟩ := wb
  refine ⟨rfl, rfl, ?_, ?_⟩
  · refine (((((((((((((((AgreeFrom.refl _ t).setStackSp (b + 8)).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_
      ).write32_left _ ?_).write8_left _ ?_).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_
      ).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_) <;>
      (rw [UInt64.toNat_add]; simp; omega)
  simp only [memReadU64_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | assumption) only [Kit.readU64_writeU64_same, Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.rd_w32_off, Kit.m_w64_off, Kit.m_w8_off, Kit.mem_writeU8_self, w0, w1, w2, w3]

end Spec.Amm
