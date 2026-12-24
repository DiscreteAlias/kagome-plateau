import Kagome.Certificate.Rows5

/-! Closed computations on the original nonadjacent witness.
Sequencing these proofs bounds peak memory in the kernel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
namespace Kagome.Local29
open Gate

theorem hop_26_23 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,left,free,free] witness = -1249235949 := by decide +kernel

theorem pair_26_23 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,both,free,free] witness = 0 := by decide +kernel

theorem hop_23_22 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free] witness = -1557158552 := by decide +kernel

theorem pair_23_22 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_22_26 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,right,free,free] witness = -619263916 := by decide +kernel

theorem pair_22_26 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,both,free,free] witness = 0 := by decide +kernel

theorem hop_23_18 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,left,free,free,free,free,free] witness = -3159852215 := by decide +kernel

theorem pair_23_18 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,both,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_19_18 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free] witness = -4039716598 := by decide +kernel

theorem pair_19_18 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_11_10 :
    score [free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -3783849825 := by decide +kernel

theorem pair_11_10 :
    score [free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

end Kagome.Local29
