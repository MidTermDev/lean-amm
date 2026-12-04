import Spec.Auto
import Spec.Built.counter
import Examples.Counter

/-! counter: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem counter_loop_15 : SkipLoopAt Built.counterIs 15 28 2 3 4 := by simp [SkipLoopAt]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem counter_refines : Refines Built.counter Examples.Counter.entrypoint := by
  refine_auto counter Examples.Counter [counter_loop_15]
    [5 => 14, 17 => 25, 37 => 39, 39 => 57, 42 => 57, 47 => 57, 53 => 55]

end Spec.Auto
