import Kagome.Certificate.Rows1

/-! Closed computations on the original nonadjacent witness.
Sequencing these proofs bounds peak memory in the kernel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
namespace Kagome.Local29
open Gate

theorem hop_27_17 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,free,free,left,free] witness = -2549743875 := by decide +kernel

theorem pair_27_17 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,both,free] witness = 0 := by decide +kernel

theorem hop_17_12 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free] witness = 239687220 := by decide +kernel

theorem pair_17_12 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_12_28 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right] witness = -903832989 := by decide +kernel

theorem pair_12_28 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both] witness = 0 := by decide +kernel

theorem hop_28_13 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left] witness = -1487596736 := by decide +kernel

theorem pair_28_13 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both] witness = 0 := by decide +kernel

theorem hop_13_12 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = -1326666988 := by decide +kernel

theorem pair_13_12 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] witness = 0 := by decide +kernel

theorem hop_21_22 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,right,free,free,free,free,free,free] witness = -1557177940 := by decide +kernel

theorem pair_21_22 :
    score [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free] witness = 0 := by decide +kernel

end Kagome.Local29
