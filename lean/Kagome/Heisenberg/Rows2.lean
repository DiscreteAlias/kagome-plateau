import Kagome.Heisenberg.Rows1

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_9_8 :
    twin [free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 414337042 := by decide +kernel

theorem pair_9_8 :
    twin [free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 8136839 := by decide +kernel

theorem hop_9_10 :
    twin [free,free,free,free,free,free,free,free,free,left,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744071825247609 := by decide +kernel

theorem pair_9_10 :
    twin [free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 30809909 := by decide +kernel

theorem hop_11_6 :
    twin [free,free,free,free,free,free,right,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744068301052656 := by decide +kernel

theorem pair_11_6 :
    twin [free,free,free,free,free,free,both,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 2384763 := by decide +kernel

theorem hop_11_10 :
    twin [free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744068919608894 := by decide +kernel

theorem pair_11_10 :
    twin [free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 4914910 := by decide +kernel

end Kagome.Isotropic
