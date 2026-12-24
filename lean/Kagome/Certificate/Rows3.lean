import Kagome.Certificate.Rows2

/-! Closed computations on the original nonadjacent witness.
Sequencing these proofs bounds peak memory in the kernel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
namespace Kagome.Local29
open Gate

theorem hop_22_28 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free,free,right] witness = -619247819 := by decide +kernel

theorem pair_22_28 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,both] witness = 0 := by decide +kernel

theorem hop_28_21 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,left] witness = -1249231895 := by decide +kernel

theorem pair_28_21 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,both] witness = 0 := by decide +kernel

theorem hop_21_20 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free] witness = -3159906759 := by decide +kernel

theorem pair_21_20 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_19_20 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,right,free,free,free,free,free,free,free,free] witness = -4039745671 := by decide +kernel

theorem pair_19_20 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_5_4 :
    score [free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -4042617156 := by decide +kernel

theorem pair_5_4 :
    score [free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_5_0 :
    score [right,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -3161844652 := by decide +kernel

theorem pair_5_0 :
    score [both,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

end Kagome.Local29
