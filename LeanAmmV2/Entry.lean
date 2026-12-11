import LeanAmmV2.Program
import LeanAmmV2.Keys

/-! The builds: one source, the protocol fee destination pinned per cluster (`LeanAmmV2.Keys`). -/

namespace LeanAmmV2

open LeanSVM

/-- Mainnet (refused by the Makefile while its fee destination is a placeholder). -/
def entrypoint (input : Ptr) : SolanaM Unit := run Keys.feeMain0 Keys.feeMain1 Keys.feeMain2 Keys.feeMain3 input
/-- Devnet. -/
def entrypointDevnet (input : Ptr) : SolanaM Unit := run Keys.feeDev0 Keys.feeDev1 Keys.feeDev2 Keys.feeDev3 input
/-- LiteSVM tests. -/
def entrypointTest (input : Ptr) : SolanaM Unit := run Keys.feeTest0 Keys.feeTest1 Keys.feeTest2 Keys.feeTest3 input

end LeanAmmV2
