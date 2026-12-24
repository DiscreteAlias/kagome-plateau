import Kagome.Certificate.Rows4

/-! Closed computations on the original nonadjacent witness.
Sequencing these proofs bounds peak memory in the kernel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
namespace Kagome.Local29
open Gate

theorem hop_9_8 :
    score [free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 239686940 := by decide +kernel

theorem pair_9_8 :
    score [free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_8_27 :
    score [free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free] witness = -2537022043 := by decide +kernel

theorem pair_8_27 :
    score [free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free] witness = 0 := by decide +kernel

theorem hop_27_9 :
    score [free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free] witness = -2549837300 := by decide +kernel

theorem pair_27_9 :
    score [free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free] witness = 0 := by decide +kernel

theorem hop_26_7 :
    score [free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free] witness = -1487694859 := by decide +kernel

theorem pair_26_7 :
    score [free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free] witness = 0 := by decide +kernel

theorem hop_7_8 :
    score [free,free,free,free,free,free,free,left,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -1326623377 := by decide +kernel

theorem pair_7_8 :
    score [free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_8_26 :
    score [free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free] witness = -903786388 := by decide +kernel

theorem pair_8_26 :
    score [free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free] witness = 0 := by decide +kernel

end Kagome.Local29
