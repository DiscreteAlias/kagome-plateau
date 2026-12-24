import Kagome.Certificate.Rows6

/-! Closed computations on the original nonadjacent witness.
Sequencing these proofs bounds peak memory in the kernel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
namespace Kagome.Local29
open Gate

theorem hop_11_6 :
    score [free,free,free,free,free,free,right,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -4415022679 := by decide +kernel

theorem pair_11_6 :
    score [free,free,free,free,free,free,both,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_7_6 :
    score [free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -3818656684 := by decide +kernel

theorem pair_7_6 :
    score [free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

end Kagome.Local29
