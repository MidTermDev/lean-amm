import Spec.Auto
import Spec.Built.hashcheck
import Examples.HashCheck

/-! hashcheck: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem hashcheck_loop_16 : SkipLoopAt Built.hashcheckIs 16 29 1 2 3 := by simp [SkipLoopAt]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem hashcheck_refines : Refines Built.hashcheck Examples.HashCheck.entrypoint := by
  refine_auto hashcheck Examples.HashCheck [hashcheck_loop_16]
    [6 => 15, 18 => 26, 38 => 40, 40 => 58, 43 => 58, 48 => 58, 54 => 56]

end Spec.Auto
