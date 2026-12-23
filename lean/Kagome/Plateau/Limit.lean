import Kagome.Plateau.Boundary
import Kagome.Plateau.Existence

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Epsilon formulation of the two-dimensional thermodynamic plateau.
The side threshold works simultaneously for every open-box ground state. -/

def Thermodynamic (J h : ℝ) : Prop :=
  (∀ x y : ℕ, ∃ ψ, Ground (openBox x y J h) ψ) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x y : ℕ, N ≤ x → N ≤ y →
    ∀ ψ, Ground (openBox x y J h) ψ →
      |form (openBox x y J h) ψ / (active x y).card - density J h| < ε ∧
      |form (openMoment (active x y)) ψ / (active x y).card - 7/18| < ε ∧
      |form (openMoment (active x y)) ψ / ((active x y).card / 2 : ℝ) - 7/9| < ε

theorem threshold (L : ℕ) (A B : ℝ) {ε : ℝ} (eps : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ L ≤ N ∧ 15*A < ε*N ∧ 15*B < ε*N := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (15*A) (15*B) / ε)
  let N := n+L+1
  have big := lt_of_lt_of_le hn (Nat.cast_le.mpr (show n ≤ N by unfold N; omega))
  rw [div_lt_iff₀ eps,mul_comm (N:ℝ)] at big
  exact ⟨N,by unfold N; omega,by unfold N; omega,(le_max_left _ _).trans_lt big,
    (le_max_right _ _).trans_lt big⟩

theorem interior {c J h : ℝ} (lo : (3-c)*J < h) (hi : h < 3*J) :
    ∃ d : ℝ, 0 < d ∧ (3-c)*J < h-d ∧ h+d < 3*J := by
  let d := min (h-(3-c)*J) (3*J-h)
  have p : 0 < d := lt_min (sub_pos.mpr lo) (sub_pos.mpr hi)
  exact ⟨d/2,half_pos p,by linarith only [p,show d ≤ h-(3-c)*J from min_le_left _ _],
    by linarith only [p,show d ≤ 3*J-h from min_le_right _ _]⟩

theorem open_limit {L : ℕ} {c J h : ℝ} (uniform : Uniform L c)
    (pos : 0 < J) (lo : (3-c)*J < h) (hi : h < 3*J) : Thermodynamic J h := by
  refine ⟨fun x y => ground_exists _,?_⟩
  intro ε eps
  obtain ⟨d,dp,ml,mh⟩ := interior lo hi
  let A := toll J h + |density J h|
  let B := (2*toll J h + d) / d + 7/18
  have a : 0 ≤ A := by unfold A toll; positivity
  have b : 0 ≤ B := by unfold B toll; positivity
  obtain ⟨N,hn,big,ne,nm⟩ := threshold L A B (half_pos eps)
  refine ⟨N,fun x y hx hy ψ g => ?_⟩
  let u := right (pad x) (pad y)
  let v := above (pad x) (pad y)
  let χ := boxPaint (padding (x:=x)) (padding (x:=y))
  have hχ : χ u = 1 ∧ χ v = -1 := box_colors _ _
  have fit : Long u v L := periods_box
    ((big.trans hx).trans (larger x).1.le) ((big.trans hy).trans (larger y).1.le)
  have bound := uniform _ u v (generated_box _ _) fit χ hχ.1 hχ.2
  have econ := energy_surface u v χ hχ.1 hχ.2 bound pos lo hi (active x y) g
  have mag := magnetic_surface u v χ hχ.1 hχ.2 bound pos lo hi (active x y) g dp ml mh
  have one := per_spin hn hx hy a ne econ
  have two := per_spin hn hx hy b nm mag
  refine ⟨one.trans (half_lt_self eps),two.trans (half_lt_self eps),?_⟩
  rw [div_div_eq_mul_div,show (7/9:ℝ) = 2*(7/18) by norm_num,mul_comm _ (2:ℝ),
    mul_div_assoc,← mul_sub,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith only [two]

end Kagome.Plateau
