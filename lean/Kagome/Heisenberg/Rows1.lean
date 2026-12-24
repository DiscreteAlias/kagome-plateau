import Kagome.Heisenberg.Rows0

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_5_0 :
    twin [right,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744069571553179 := by decide +kernel

theorem pair_5_0 :
    twin [both,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 7544534 := by decide +kernel

theorem hop_5_4 :
    twin [free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744068877450845 := by decide +kernel

theorem pair_5_4 :
    twin [free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 6117564 := by decide +kernel

theorem hop_7_6 :
    twin [free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744068806731018 := by decide +kernel

theorem pair_7_6 :
    twin [free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 4709222 := by decide +kernel

theorem hop_7_8 :
    twin [free,free,free,free,free,free,free,left,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744071785491294 := by decide +kernel

theorem pair_7_8 :
    twin [free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 28523364 := by decide +kernel

end Kagome.Isotropic
