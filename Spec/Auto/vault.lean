import Spec.Auto
import Spec.Built.vault
import Examples.Vault

/-! vault: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem vault_loop_33 : SkipLoopAt Built.vaultIs 33 46 2 6 5 := by simp [SkipLoopAt]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem vault_refines : Refines Built.vault Examples.Vault.entrypoint := by
  refine_auto vault Examples.Vault [vault_loop_33]
    [5 => 14, 15 => 23, 24 => 32, 35 => 43, 62 => 64, 64 => 82, 67 => 82, 72 => 82, 78 => 80, 89 => 91, 91 => 109, 94 => 109, 99 => 109, 105 => 107, 118 => 120, 120 => 138, 123 => 138, 128 => 138, 134 => 136]

end Spec.Auto
