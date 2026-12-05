import AmmSpec.Amm.WithdrawFinal
import AmmSpec.Amm.DepositFinal
import AmmSpec.Amm.CurveFinal
import AmmSpec.Amm.RefusedFinal

/-!
# The AMM build refines its source on every instruction

`amm_refines_cpi`: build/lean_amm.so refines `LeanAmm.entrypoint` on every pool opening (`OpenPoolIx`), deposit
(`DepositIx`), swap (`SwapIx`), withdrawal (`WithdrawIx`) and curve opening (`OpenCurveIx`) input, and on every
input the program refuses at once (`RefusedIx`: an empty instruction, a first byte of 5 to 255, or another number
of accounts than the instruction takes), so on every input whose layout is valid, for every CPI handler that

* sees only what a called program sees (`CpiSeesContents`: for account infos laid out as Agave serializes
  accounts, its answer depends on the invocation's contents and the accounts' bytes, not on where in the
  caller's stack the structures lie),
* leaves each account it may write with at most 10 MiB of data (`CpiLensBounded`: for such infos, an account
  that had at most 10 MiB still has), and
* does not resize an account in a token transfer (`CpiKeepsLens`: only a `TransferChecked` to SPL Token or
  Token-2022 with such infos is constrained).

Each is narrowed to the invocations the AMM makes, so that it is plausibly true of Agave's own CPI and the theorem
says something of the real runtime: Agave translates an invocation into owned values, reading an account info's
bytes through its pointers and matching infos by key (`Spec/Cpi.lean`); `set_data_length` refuses an account above
10 MiB (`CpiLen.lean`); neither token program resizes an account in `TransferChecked` (`DepLemmas.lean`). Each
docstring says why. This is argued from Agave's code, not proven: Agave has no formal semantics. The handler is
also a fixed function of the memory and the invocation; Agave's state outside the caller's memory (the
transaction's accounts as the runtime holds them) is the same for the two runs compared, which make the same calls
in the same order.
-/

namespace Spec.Amm
open LeanSVM

theorem refinesOn_or {P Q : SvmState → Prop} {p : Prog} {src : Ptr → SolanaM Unit}
    (hP : RefinesOn P p src) (hQ : RefinesOn Q p src) : RefinesOn (fun env => P env ∨ Q env) p src :=
  fun env env' fuel r0 hl h hr => h.elim (fun h => hP env env' fuel r0 hl h hr) (fun h => hQ env env' fuel r0 hl h hr)

theorem refinesOn_mono {P Q : SvmState → Prop} {p : Prog} {src : Ptr → SolanaM Unit}
    (hP : RefinesOn P p src) (hQP : ∀ env, Q env → P env) : RefinesOn Q p src :=
  fun env env' fuel r0 hl h hr => hP env env' fuel r0 hl (hQP env h) hr

/-- Any input with a valid layout: one of the AMM's five instructions (a swap, a deposit, a withdrawal, a pool
opening or a curve opening), or one the program refuses at once (`RefusedIx`). -/
def AmmIx (env : SvmState) : Prop :=
  SwapIx env ∨ DepositIx env ∨ WithdrawIx env ∨ OpenPoolIx env ∨ OpenCurveIx env ∨ RefusedIx env

theorem amm_refines_cpi :
    RefinesOn (fun env => AmmIx env ∧ CpiSeesContents env.cpiHandler ∧ CpiLensBounded env.cpiHandler ∧
      CpiKeepsLens env.cpiHandler) Built.lean_amm LeanAmm.entrypoint := by
  refine refinesOn_mono (refinesOn_or amm_swap_refines_cpi (refinesOn_or amm_deposit_refines_cpi
    (refinesOn_or amm_withdraw_refines_cpi (refinesOn_or amm_open_pool_refines_cpi
      (refinesOn_or amm_open_curve_refines_cpi amm_refused_refines))))) ?_
  rintro env ⟨hx | hx | hx | hx | hx | hx, hH, hL, hK⟩
  · exact Or.inl ⟨hx, hH⟩
  · exact Or.inr (Or.inl ⟨hx, hH, hK⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx, hH, hL⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hH⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hH⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))

end Spec.Amm
