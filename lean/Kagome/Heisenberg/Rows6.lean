import Kagome.Heisenberg.Rows5

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_0_24 :
    twin [left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free] stateTree % radix = 18446744072182028632 := by decide +kernel

theorem pair_0_24 :
    twin [both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free] stateTree % radix = 62789263 := by decide +kernel

theorem hop_24_1 :
    twin [free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free] stateTree % radix = 18446744072856092953 := by decide +kernel

theorem pair_24_1 :
    twin [free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free] stateTree % radix = 31029071 := by decide +kernel

theorem hop_24_9 :
    twin [free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free] stateTree % radix = 18446744072560440043 := by decide +kernel

theorem pair_24_9 :
    twin [free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free] stateTree % radix = 11611988 := by decide +kernel

theorem hop_10_24 :
    twin [free,free,free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free] stateTree % radix = 18446744071828443799 := by decide +kernel

theorem pair_10_24 :
    twin [free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free] stateTree % radix = 35415301 := by decide +kernel

end Kagome.Isotropic
