import Kagome.Certificate.Batch
import Kagome.Certificate.Rows7
import Kagome.Variational.Result

/-! The nonadjacent witness discharges the XXZ premise of the 29-site
width reduction. The tighter Heisenberg calculation is separate. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace Kagome.Local29
open Variational

theorem layout : Layout positions witness := ⟨ordering.1,ordering.2,allFive⟩

theorem bonds : Batch witness codes (-91148538298) 0 := by
  have rows :=
    (Batch.active hop_15_16 pair_15_16
    (Batch.outer
    (Batch.outer
    (Batch.active hop_15_14 pair_15_14
    (Batch.outer
    (Batch.outer
    (Batch.outer
    (Batch.active hop_13_14 pair_13_14
    (Batch.outer
    (Batch.active smallHop pair_3_4
    (Batch.outer
    (Batch.outer
    (Batch.active hop_3_2 pair_3_2
    (Batch.outer
    (Batch.outer
    (Batch.active hop_25_1 pair_25_1
    (Batch.active hop_1_2 pair_1_2
    (Batch.active hop_2_25 pair_2_25
    (Batch.active hop_25_17 pair_25_17
    (Batch.active hop_17_16 pair_17_16
    (Batch.active hop_16_25 pair_16_25
    (Batch.active hop_12_27 pair_12_27
    (Batch.active hop_27_17 pair_27_17
    (Batch.active hop_17_12 pair_17_12
    (Batch.active hop_12_28 pair_12_28
    (Batch.active hop_28_13 pair_28_13
    (Batch.active hop_13_12 pair_13_12
    (Batch.active hop_21_22 pair_21_22
    (Batch.active hop_22_28 pair_22_28
    (Batch.active hop_28_21 pair_28_21
    (Batch.active hop_21_20 pair_21_20
    (Batch.outer
    (Batch.outer
    (Batch.outer
    (Batch.active hop_19_20 pair_19_20
    (Batch.outer
    (Batch.outer
    (Batch.active hop_5_4 pair_5_4
    (Batch.outer
    (Batch.outer
    (Batch.outer
    (Batch.active hop_5_0 pair_5_0
    (Batch.active hop_0_24 pair_0_24
    (Batch.active hop_24_1 pair_24_1
    (Batch.active hop_1_0 pair_1_0
    (Batch.active hop_9_10 pair_9_10
    (Batch.active hop_10_24 pair_10_24
    (Batch.active hop_24_9 pair_24_9
    (Batch.active hop_9_8 pair_9_8
    (Batch.active hop_8_27 pair_8_27
    (Batch.active hop_27_9 pair_27_9
    (Batch.active hop_26_7 pair_26_7
    (Batch.active hop_7_8 pair_7_8
    (Batch.active hop_8_26 pair_8_26
    (Batch.active hop_26_23 pair_26_23
    (Batch.active hop_23_22 pair_23_22
    (Batch.active hop_22_26 pair_22_26
    (Batch.outer
    (Batch.outer
    (Batch.active hop_23_18 pair_23_18
    (Batch.outer
    (Batch.outer
    (Batch.active hop_19_18 pair_19_18
    (Batch.outer
    (Batch.active hop_11_10 pair_11_10
    (Batch.outer
    (Batch.outer
    (Batch.outer
    (Batch.active hop_11_6 pair_11_6
    (Batch.outer
    (Batch.outer
    (Batch.active hop_7_6 pair_7_6
    (Batch.nil (t := witness))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact rows

/-- The amplitudes use the same site order in all three sums. -/
noncomputable def amplitudes : Coeff := read positions witness

theorem sums : intD amplitudes = 19423135533 ∧
    intT amplitudes = -91148538298 ∧ intP amplitudes = 0 := by
  refine ⟨?_,bonds.physical layout⟩
  rw [amplitudes,layout.norm,free_sites,normRow]

theorem certified : Certificate 19423135533 (-91148538298) 0 := ⟨amplitudes,sums⟩

/-- The stated XXZ range in the note. No finite-calculation premise. -/
theorem xxz_upper {Δ : ℝ} (range : -(1/2) < Δ) (n : ℕ) :
    max (finiteWidth n Δ) (bulkWidth Δ) ≤ 5967139367 / 19423135533 ∧
      (5967139367:ℝ) / 19423135533 < 308/1000 :=
  xxz_if certified range n

/-- The same upper inequality at the endpoint of the positivity argument.
This says nothing about existence of a positive plateau there. -/
theorem xxz_closed {Δ : ℝ} (range : -(1/2) ≤ Δ) (n : ℕ) :
    max (finiteWidth n Δ) (bulkWidth Δ) ≤ 5967139367 / 19423135533 :=
  (both_widths (by norm_num) certified range n).trans_eq (by norm_num [quotient])

end Kagome.Local29
