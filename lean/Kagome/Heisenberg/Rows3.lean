import Kagome.Heisenberg.Rows2

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_13_12 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744071783558480 := by decide +kernel

theorem pair_13_12 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 28589263 := by decide +kernel

theorem hop_13_14 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,left,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744068810072403 := by decide +kernel

theorem pair_13_14 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 4720230 := by decide +kernel

theorem hop_15_14 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744068301117001 := by decide +kernel

theorem pair_15_14 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 2384927 := by decide +kernel

theorem hop_15_16 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,right,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744068916326631 := by decide +kernel

theorem pair_15_16 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 4899963 := by decide +kernel

end Kagome.Isotropic
