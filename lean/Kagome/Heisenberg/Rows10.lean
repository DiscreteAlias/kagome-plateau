import Kagome.Heisenberg.Rows9

/-! Exact residue reductions on the full five-flip vector.
Each pair of rows corresponds to one directed term of a physical face. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29.Gate

theorem hop_12_28 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right] stateTree % radix = 18446744072693554261 := by decide +kernel

theorem pair_12_28 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both] stateTree % radix = 11438007 := by decide +kernel

theorem hop_28_13 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left] stateTree % radix = 18446744071770302419 := by decide +kernel

theorem pair_28_13 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both] stateTree % radix = 32892355 := by decide +kernel

theorem hop_28_21 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,right,free,free,free,free,free,free,left] stateTree % radix = 18446744072251685576 := by decide +kernel

theorem pair_28_21 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,free,both] stateTree % radix = 62094479 := by decide +kernel

theorem hop_22_28 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,left,free,free,free,free,free,right] stateTree % radix = 18446744072880214335 := by decide +kernel

theorem pair_22_28 :
    twin [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,both,free,free,free,free,free,both] stateTree % radix = 31215270 := by decide +kernel

end Kagome.Isotropic
