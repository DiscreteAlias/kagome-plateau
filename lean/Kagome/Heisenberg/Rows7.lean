import Kagome.Heisenberg.Rows6

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_25_1 :
    twin [free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free] stateTree % radix = 18446744072855690348 := by decide +kernel

theorem pair_25_1 :
    twin [free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free] stateTree % radix = 31047707 := by decide +kernel

theorem hop_2_25 :
    twin [free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free] stateTree % radix = 18446744072181975090 := by decide +kernel

theorem pair_2_25 :
    twin [free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free] stateTree % radix = 62811257 := by decide +kernel

theorem hop_16_25 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,right,free,free,free] stateTree % radix = 18446744071823778741 := by decide +kernel

theorem pair_16_25 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,both,free,free,free] stateTree % radix = 35375537 := by decide +kernel

theorem hop_25_17 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,left,free,free,free] stateTree % radix = 18446744072564057030 := by decide +kernel

theorem pair_25_17 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,both,free,free,free] stateTree % radix = 11618011 := by decide +kernel

end Kagome.Isotropic
