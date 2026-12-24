import Kagome.Heisenberg.Vector
import Kagome.Heisenberg.Fast

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_1_0 :
    twin [right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744071498233574 := by decide +kernel

theorem pair_1_0 :
    twin [both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18819762 := by decide +kernel

theorem hop_1_2 :
    twin [free,left,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744071498550149 := by decide +kernel

theorem pair_1_2 :
    twin [free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18814077 := by decide +kernel

theorem hop_3_2 :
    twin [free,free,right,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744069572045476 := by decide +kernel

theorem pair_3_2 :
    twin [free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 7545983 := by decide +kernel

theorem hop_3_4 :
    twin [free,free,free,left,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 18446744068877682051 := by decide +kernel

theorem pair_3_4 :
    twin [free,free,free,both,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] stateTree % radix = 6120857 := by decide +kernel

end Kagome.Isotropic
