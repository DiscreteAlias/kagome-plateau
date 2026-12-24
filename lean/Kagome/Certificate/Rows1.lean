import Kagome.Certificate.Rows0

/-! Closed computations on the original nonadjacent witness.
Sequencing these proofs bounds peak memory in the kernel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
namespace Kagome.Local29
open Gate

theorem hop_1_2 :
    score [free,left,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -1535647925 := by decide +kernel

theorem pair_1_2 :
    score [free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_2_25 :
    score [free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free] witness = -1273338850 := by decide +kernel

theorem pair_2_25 :
    score [free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free] witness = 0 := by decide +kernel

theorem hop_25_17 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,left,free,free,free] witness = -933430427 := by decide +kernel

theorem pair_25_17 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,both,free,free,free] witness = 0 := by decide +kernel

theorem hop_17_16 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free] witness = -1306957537 := by decide +kernel

theorem pair_17_16 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_16_25 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,right,free,free,free] witness = -1483743327 := by decide +kernel

theorem pair_16_25 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,both,free,free,free] witness = 0 := by decide +kernel

theorem hop_12_27 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free] witness = -2537140742 := by decide +kernel

theorem pair_12_27 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free] witness = 0 := by decide +kernel

end Kagome.Local29
