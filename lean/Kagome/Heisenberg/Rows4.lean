import Kagome.Heisenberg.Rows3

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_17_12 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 414277043 := by decide +kernel

theorem pair_17_12 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 8134602 := by decide +kernel

theorem hop_17_16 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744071827143890 := by decide +kernel

theorem pair_17_16 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 30717177 := by decide +kernel

theorem hop_19_18 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,left,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744068889019522 := by decide +kernel

theorem pair_19_18 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free,free] stateTree % radix = 5704038 := by decide +kernel

theorem hop_19_20 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,right,free,free,free,free,free,free,free,free] stateTree % radix = 18446744068888779724 := by decide +kernel

theorem pair_19_20 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,both,free,free,free,free,free,free,free,free] stateTree % radix = 5702109 := by decide +kernel

end Kagome.Isotropic
