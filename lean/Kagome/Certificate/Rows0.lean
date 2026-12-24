import Kagome.Certificate.Checks

/-! Closed computations on the original nonadjacent witness.
Sequencing these proofs bounds peak memory in the kernel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
namespace Kagome.Local29
open Gate

theorem hop_15_16 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,right,free,free,free,free,free,free,free,free,free,free,free,free] witness = -3783945786 := by decide +kernel

theorem pair_15_16 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_15_14 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -4415023315 := by decide +kernel

theorem pair_15_14 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_13_14 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,left,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -3818568160 := by decide +kernel

theorem pair_13_14 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem pair_3_4 :
    score [free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_3_2 :
    score [free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -3161824840 := by decide +kernel

theorem pair_3_2 :
    score [free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_25_1 :
    score [free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free] witness = -628612963 := by decide +kernel

theorem pair_25_1 :
    score [free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free] witness = 0 := by decide +kernel

end Kagome.Local29
