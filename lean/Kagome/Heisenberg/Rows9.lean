import Kagome.Heisenberg.Rows8

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_8_27 :
    twin [free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free] stateTree % radix = 18446744070289262916 := by decide +kernel

theorem pair_8_27 :
    twin [free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free] stateTree % radix = 48711710 := by decide +kernel

theorem hop_27_9 :
    twin [free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free] stateTree % radix = 18446744070181024604 := by decide +kernel

theorem pair_27_9 :
    twin [free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free] stateTree % radix = 47861225 := by decide +kernel

theorem hop_12_27 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free] stateTree % radix = 18446744070283593937 := by decide +kernel

theorem pair_12_27 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free] stateTree % radix = 48696777 := by decide +kernel

theorem hop_27_17 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,free,free,left,free] stateTree % radix = 18446744070186789176 := by decide +kernel

theorem pair_27_17 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,both,free] stateTree % radix = 47873049 := by decide +kernel

end Kagome.Isotropic
