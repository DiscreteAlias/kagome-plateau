import Kagome.Heisenberg.Index
import Kagome.Heisenberg.Rows10
import Kagome.Certificate.Batch
import Kagome.Variational.Result

/-! All directed rows of the full five-spin witness, in physical order.
Each nonzero row uses the residue theorem and the same magnitude bound.
Even the rows on the exterior are included in the batch index. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29 (Batch codes)
open Kagome.Variational

theorem bonds : Batch stateTree codes (-117005909084) 1037375469 := by
  have rows :=
    (Batch.active (signed bounded hop_15_16 (-4793224985) (by decide) (by decide) (by decide))
      (signed bounded pair_15_16 (4899963) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_15_14 (-5408434615) (by decide) (by decide) (by decide))
      (signed bounded pair_15_14 (2384927) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_13_14 (-4899479213) (by decide) (by decide) (by decide))
      (signed bounded pair_13_14 (4720230) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.active (signed bounded hop_3_4 (-4831869565) (by decide) (by decide) (by decide))
      (signed bounded pair_3_4 (6120857) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_3_2 (-4137506140) (by decide) (by decide) (by decide))
      (signed bounded pair_3_2 (7545983) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_25_1 (-853861268) (by decide) (by decide) (by decide))
      (signed bounded pair_25_1 (31047707) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_1_2 (-2211001467) (by decide) (by decide) (by decide))
      (signed bounded pair_1_2 (18814077) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_2_25 (-1527576526) (by decide) (by decide) (by decide))
      (signed bounded pair_2_25 (62811257) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_25_17 (-1145494586) (by decide) (by decide) (by decide))
      (signed bounded pair_25_17 (11618011) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_17_16 (-1882407726) (by decide) (by decide) (by decide))
      (signed bounded pair_17_16 (30717177) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_16_25 (-1885772875) (by decide) (by decide) (by decide))
      (signed bounded pair_16_25 (35375537) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_12_27 (-3425957679) (by decide) (by decide) (by decide))
      (signed bounded pair_12_27 (48696777) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_27_17 (-3522762440) (by decide) (by decide) (by decide))
      (signed bounded pair_27_17 (47873049) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_17_12 (414277043) (by decide) (by decide) (by decide))
      (signed bounded pair_17_12 (8134602) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_12_28 (-1015997355) (by decide) (by decide) (by decide))
      (signed bounded pair_12_28 (11438007) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_28_13 (-1939249197) (by decide) (by decide) (by decide))
      (signed bounded pair_28_13 (32892355) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_13_12 (-1925993136) (by decide) (by decide) (by decide))
      (signed bounded pair_13_12 (28589263) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_21_22 (-2274901840) (by decide) (by decide) (by decide))
      (signed bounded pair_21_22 (18525995) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_22_28 (-829337281) (by decide) (by decide) (by decide))
      (signed bounded pair_22_28 (31215270) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_28_21 (-1457866040) (by decide) (by decide) (by decide))
      (signed bounded pair_28_21 (62094479) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_21_20 (-4127680460) (by decide) (by decide) (by decide))
      (signed bounded pair_21_20 (7453824) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_19_20 (-4820771892) (by decide) (by decide) (by decide))
      (signed bounded pair_19_20 (5702109) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_5_4 (-4832100771) (by decide) (by decide) (by decide))
      (signed bounded pair_5_4 (6117564) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_5_0 (-4137998437) (by decide) (by decide) (by decide))
      (signed bounded pair_5_0 (7544534) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_0_24 (-1527522984) (by decide) (by decide) (by decide))
      (signed bounded pair_0_24 (62789263) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_24_1 (-853458663) (by decide) (by decide) (by decide))
      (signed bounded pair_24_1 (31029071) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_1_0 (-2211318042) (by decide) (by decide) (by decide))
      (signed bounded pair_1_0 (18819762) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_9_10 (-1884304007) (by decide) (by decide) (by decide))
      (signed bounded pair_9_10 (30809909) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_10_24 (-1881107817) (by decide) (by decide) (by decide))
      (signed bounded pair_10_24 (35415301) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_24_9 (-1149111573) (by decide) (by decide) (by decide))
      (signed bounded pair_24_9 (11611988) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_9_8 (414337042) (by decide) (by decide) (by decide))
      (signed bounded pair_9_8 (8136839) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_8_27 (-3420288700) (by decide) (by decide) (by decide))
      (signed bounded pair_8_27 (48711710) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_27_9 (-3528527012) (by decide) (by decide) (by decide))
      (signed bounded pair_27_9 (47861225) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_26_7 (-1943907868) (by decide) (by decide) (by decide))
      (signed bounded pair_26_7 (32861780) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_7_8 (-1924060322) (by decide) (by decide) (by decide))
      (signed bounded pair_7_8 (28523364) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_8_26 (-1012497226) (by decide) (by decide) (by decide))
      (signed bounded pair_8_26 (11441667) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_26_23 (-1457909094) (by decide) (by decide) (by decide))
      (signed bounded pair_26_23 (62105576) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_23_22 (-2274587776) (by decide) (by decide) (by decide))
      (signed bounded pair_23_22 (18516749) (by decide) (by decide) (by decide))
    (Batch.active (signed bounded hop_22_26 (-829761149) (by decide) (by decide) (by decide))
      (signed bounded pair_22_26 (31237442) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_23_18 (-4127121068) (by decide) (by decide) (by decide))
      (signed bounded pair_23_18 (7457336) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_19_18 (-4820532094) (by decide) (by decide) (by decide))
      (signed bounded pair_19_18 (5704038) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.active (signed bounded hop_11_10 (-4789942722) (by decide) (by decide) (by decide))
      (signed bounded pair_11_10 (4914910) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_11_6 (-5408498960) (by decide) (by decide) (by decide))
      (signed bounded pair_11_6 (2384763) (by decide) (by decide) (by decide))
    (Batch.outer
    (Batch.outer
    (Batch.active (signed bounded hop_7_6 (-4902820598) (by decide) (by decide) (by decide))
      (signed bounded pair_7_6 (4709222) (by decide) (by decide) (by decide))
    (Batch.nil (t := stateTree))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact rows

theorem sums : intD amplitudes = 24209798462 ∧
    intT amplitudes = -117005909084 ∧ intP amplitudes = 1037375469 :=
  ⟨norm,bonds.physical layout⟩

theorem certified : Certificate 24209798462 (-117005909084) 1037375469 :=
  ⟨amplitudes,sums⟩

end Kagome.Isotropic
