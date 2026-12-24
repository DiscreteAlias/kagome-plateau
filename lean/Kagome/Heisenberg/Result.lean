import Kagome.Heisenberg.Assembly
import Kagome.Certificate.Result

/-! Numerical upper bounds in units of transverse exchange. The periods
are the square sides 3(n+3). The bulk comparison is the energy-density
agreement defined in Variational.Width. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Isotropic
open Kagome.Variational

/-- Both widths at the isotropic point, without any certificate hypothesis. -/
theorem heisenberg_upper (n : ℕ) :
    max (finiteWidth n 1) (bulkWidth 1) ≤ 5080458695 / 24209798462 ∧
      (5080458695:ℝ) / 24209798462 < 210/1000 :=
  heisenberg_if certified n

/-- Direct strict form of the numerical statement. -/
theorem below_210 (n : ℕ) :
    finiteWidth n 1 < 210/1000 ∧ bulkWidth 1 < 210/1000 :=
  max_lt_iff.mp ((heisenberg_upper n).1.trans_lt (heisenberg_upper n).2)

/-- The same trial can compete throughout the XXZ family. The stronger
of two independently checked bounds is valid at each anisotropy. -/
theorem two_witnesses {Δ : ℝ} (range : -(1/2) ≤ Δ) (n : ℕ) :
    max (finiteWidth n Δ) (bulkWidth Δ) ≤
      min ((4043083226 + 1037375469 * Δ) / 24209798462) (5967139367 / 19423135533) := by
  refine le_min ?_ (Kagome.Local29.xxz_closed range n)
  refine (both_widths (by norm_num) certified range n).trans_eq ?_
  unfold quotient
  push_cast
  ring

theorem easy_plane {Δ : ℝ} (lo : -(1/2) ≤ Δ) (hi : Δ ≤ 1) (n : ℕ) :
    max (finiteWidth n Δ) (bulkWidth Δ) < 210/1000 := by
  have b := (two_witnesses lo n).trans (min_le_left _ _)
  exact b.trans_lt (by linarith)

/-- At every field offset strictly above the rational bound the
close-packed line already loses in every finite volume of this family. -/
theorem finite_gain (n : ℕ) {μ : ℝ} (h : 5080458695 / 24209798462 < μ) :
    difference n 1 μ < 0 := by
  let d := side_three n
  have b := certificate_block (by norm_num) certified 1 n 0
  obtain ⟨_,p⟩ := packed (Δ:=1) (ε:=quotient 1 24209798462 (-117005909084) 1037375469)
    (hue d) (hue_ex d) (hue_ey d) {0} (by simp) (by simp)
    (fun x _ => four_centers (side_big n) x) (by simpa using b)
  refine (variational μ p).trans_lt ?_
  rw [Finset.card_singleton,Nat.cast_one,one_mul,sub_neg]
  norm_num [quotient] at h ⊢
  exact h

/-- One extra flip per 36 spins on even sides. The energy gain survives
division by volume, which is essential for the bulk conclusion. -/
theorem density_gain (n : ℕ) (even : 2 ∣ side n) (μ : ℝ) :
    difference n 1 μ / volume n ≤ (5080458695 / 24209798462 - μ) / 36 := by
  have h := even_bound n even (fun x _ => certificate_block (by norm_num) certified 1 n x) μ
  norm_num [quotient] at h ⊢
  exact h

end Kagome.Isotropic
