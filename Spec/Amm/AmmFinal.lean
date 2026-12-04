import Spec.Amm.WithdrawFinal
import Spec.Amm.DepositFinal
import Spec.Amm.CurveFinal

/-!
# The AMM build refines its source on every instruction

`amm_refines_cpi`: build/lean_amm.so refines `LeanAmm.entrypoint` on every pool opening (`OpenPoolIx`), deposit
(`DepositIx`), swap (`SwapIx`), withdrawal (`WithdrawIx`) and curve opening (`OpenCurveIx`) input, for every CPI
handler that

* sees only what a called program sees (`CpiSeesContents`),
* leaves each account it may write with at most 10 MiB of data (`CpiLensBounded`), and
* never resizes an account (`CpiKeepsLens`; true of every call the AMM makes: SPL Token and Token-2022 transfers,
  mints and burns).
-/

namespace Spec.Amm
open LeanSVM

theorem refinesOn_or {P Q : SvmState → Prop} {p : Prog} {src : Ptr → SolanaM Unit}
    (hP : RefinesOn P p src) (hQ : RefinesOn Q p src) : RefinesOn (fun env => P env ∨ Q env) p src :=
  fun env env' fuel r0 hl h hr => h.elim (fun h => hP env env' fuel r0 hl h hr) (fun h => hQ env env' fuel r0 hl h hr)

theorem refinesOn_mono {P Q : SvmState → Prop} {p : Prog} {src : Ptr → SolanaM Unit}
    (hP : RefinesOn P p src) (hQP : ∀ env, Q env → P env) : RefinesOn Q p src :=
  fun env env' fuel r0 hl h hr => hP env env' fuel r0 hl (hQP env h) hr

/-- An input of any of the AMM's five instructions: a swap, a deposit, a withdrawal, a pool opening or a curve
opening. -/
def AmmIx (env : SvmState) : Prop :=
  SwapIx env ∨ DepositIx env ∨ WithdrawIx env ∨ OpenPoolIx env ∨ OpenCurveIx env

theorem amm_refines_cpi :
    RefinesOn (fun env => AmmIx env ∧ CpiSeesContents env.cpiHandler ∧ CpiLensBounded env.cpiHandler ∧
      CpiKeepsLens env.cpiHandler) Built.lean_amm LeanAmm.entrypoint := by
  refine refinesOn_mono (refinesOn_or amm_swap_refines_cpi (refinesOn_or amm_deposit_refines_cpi
    (refinesOn_or amm_withdraw_refines_cpi (refinesOn_or amm_open_pool_refines_cpi amm_open_curve_refines_cpi)))) ?_
  rintro env ⟨hx | hx | hx | hx | hx, hH, hL, hK⟩
  · exact Or.inl ⟨hx, hH⟩
  · exact Or.inr (Or.inl ⟨hx, hH, hK⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx, hH, hL⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hH⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hH⟩)))

end Spec.Amm
