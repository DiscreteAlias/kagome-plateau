import Kagome.Certificate.Vector

/-! Closed computations on the original nonadjacent witness.
Sequencing these proofs bounds peak memory in the kernel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
namespace Kagome.Local29
open Gate

theorem smallHop :
    score [free,free,free,left,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -4042608662 := by decide +kernel

theorem allFive :
    five witness 0 = true := by decide +kernel

theorem countWords :
    leafCount witness = 32425 := by decide +kernel

theorem normRow :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 19423135533 := by decide +kernel

end Kagome.Local29
