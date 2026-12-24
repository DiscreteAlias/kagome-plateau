import Kagome.Certificate.Rows3

/-! Closed computations on the original nonadjacent witness.
Sequencing these proofs bounds peak memory in the kernel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
namespace Kagome.Local29
open Gate

theorem hop_0_24 :
    score [left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free] witness = -1273339135 := by decide +kernel

theorem pair_0_24 :
    score [both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_24_1 :
    score [free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free] witness = -628590249 := by decide +kernel

theorem pair_24_1 :
    score [free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_1_0 :
    score [right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -1535671935 := by decide +kernel

theorem pair_1_0 :
    score [both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_9_10 :
    score [free,free,free,free,free,free,free,free,free,left,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -1307003213 := by decide +kernel

theorem pair_9_10 :
    score [free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_10_24 :
    score [free,free,free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free] witness = -1483641769 := by decide +kernel

theorem pair_10_24 :
    score [free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_24_9 :
    score [free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free] witness = -933490758 := by decide +kernel

theorem pair_24_9 :
    score [free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free] witness = 0 := by decide +kernel

end Kagome.Local29
