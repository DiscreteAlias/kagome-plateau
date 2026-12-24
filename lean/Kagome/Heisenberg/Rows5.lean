import Kagome.Heisenberg.Rows4

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_21_20 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free] stateTree % radix = 18446744069581871156 := by decide +kernel

theorem pair_21_20 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free] stateTree % radix = 7453824 := by decide +kernel

theorem hop_21_22 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,right,free,free,free,free,free,free] stateTree % radix = 18446744071434649776 := by decide +kernel

theorem pair_21_22 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free] stateTree % radix = 18525995 := by decide +kernel

theorem hop_23_18 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,left,free,free,free,free,free] stateTree % radix = 18446744069582430548 := by decide +kernel

theorem pair_23_18 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,both,free,free,free,free,free] stateTree % radix = 7457336 := by decide +kernel

theorem hop_23_22 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free] stateTree % radix = 18446744071434963840 := by decide +kernel

theorem pair_23_22 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free] stateTree % radix = 18516749 := by decide +kernel

end Kagome.Isotropic
