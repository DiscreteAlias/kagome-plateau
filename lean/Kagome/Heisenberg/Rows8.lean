import Kagome.Heisenberg.Rows7

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_26_7 :
    twin [free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free] stateTree % radix = 18446744071765643748 := by decide +kernel

theorem pair_26_7 :
    twin [free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free] stateTree % radix = 32861780 := by decide +kernel

theorem hop_8_26 :
    twin [free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free] stateTree % radix = 18446744072697054390 := by decide +kernel

theorem pair_8_26 :
    twin [free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free] stateTree % radix = 11441667 := by decide +kernel

theorem hop_22_26 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,right,free,free] stateTree % radix = 18446744072879790467 := by decide +kernel

theorem pair_22_26 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,both,free,free] stateTree % radix = 31237442 := by decide +kernel

theorem hop_26_23 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,left,free,free] stateTree % radix = 18446744072251642522 := by decide +kernel

theorem pair_26_23 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,both,free,free] stateTree % radix = 62105576 := by decide +kernel

end Kagome.Isotropic
