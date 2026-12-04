import LeanSVM

/-!
# Stepping through `SolanaM`

The lemmas every proof about a program needs: what a successful `bind`, `require` or `pure` says, and what
lean-svm's raw loads return.
-/

namespace Kit

open LeanSVM

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩
  | err c s1 => rw [hm] at h; cases h

theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  by_cases hc : c = true
  · simp only [hc, ite_true, SolanaM.pure] at h
    cases h; exact ⟨hc, rfl⟩
  · simp only [hc] at h
    cases h

theorem pure_ok {α : Type} {a b : α} {s s' : SvmState} (h : (pure a : SolanaM α) s = .ok b s') : a = b ∧ s' = s := by
  simp only [Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

@[simp] theorem bind_apply {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (s : SvmState) :
    (m >>= f) s = match m s with | .ok a s' => f a s' | .err c s' => .err c s' := rfl

@[simp] theorem pure_apply {α : Type} (a : α) (s : SvmState) : (pure a : SolanaM α) s = .ok a s := rfl

@[simp] theorem require_apply (c : Bool) (e : UInt64) (s : SvmState) :
    SolanaM.require c e s = if c then .ok () s else .err e s := by
  unfold SolanaM.require; cases c <;> rfl

@[simp] theorem rawLoadU8_apply (p : Ptr) (s : SvmState) : rawLoadU8 p s = .ok (s.readU8 p) s := rfl
@[simp] theorem rawLoadU64_apply (p : Ptr) (s : SvmState) : rawLoadU64 p s = .ok (s.readU64 p) s := rfl

end Kit
