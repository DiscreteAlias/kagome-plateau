import Kagome.Plateau.Honeycomb
import Kagome.Plateau.Magnet

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Uniform field on the periodic lattice. A triangle carries half of
the uniform field because each spin appears on exactly two faces. -/
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T)

noncomputable def exchangeSum : Operator (Spins T) :=
  ∑ f : Cells T, bonds3 (first v f) (second u f) (third f)

noncomputable def H (J h : ℝ) :=
  (J:ℂ) • exchangeSum u v - (h:ℂ) • moment (Spins T)

noncomputable def K : Operator (Spins T) :=
  ∑ f : Cells T, penalty (first v f) (second u f) (third f)

noncomputable def polarized (T : Type) [Fintype T] (J : ℝ) : ℝ :=
  -(3/2)*J*Fintype.card (Cells T)

theorem H_preserves (J h : ℝ) : Preserves (H u v J h) := by
  refine sub_pres (scale_pres _ (sum_pres _ fun f => ?_)) (scale_pres _ moment_preserves)
  exact add_pres (add_pres (bond_preserves _ _) (bond_preserves _ _)) (bond_preserves _ _)

omit [DecidableEq T] in
theorem count_both (z : Spins T → Operator (Spins T)) :
    (∑ f : Cells T, (z (first v f) + z (second u f) + z (third f))) =
      (2 : ℂ) • ∑ e, z e := by
  have shift (d : T) (f : T → Operator (Spins T)) :
      ∑ x, f (x+d) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight d) f
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,first,second,third,if_true,Bool.false_eq_true,if_false]
  simp only [sum_add_distrib,Spins,Fintype.sum_sum_type]
  rw [shift v (fun x => z (.inl x)),shift u (fun x => z (.inr (.inl x)))]
  module

theorem exchange_expansion :
    exchangeSum u v = K u v + (3:ℂ) • moment (Spins T) -
      ((3/2:ℂ) * Fintype.card (Cells T)) • (1 : Operator (Spins T)) := by
  unfold exchangeSum
  simp only [triangle_shift,sum_sub_distrib,sum_add_distrib,← smul_sum]
  have h : (∑ f : Cells T, sumZ (first v f) (second u f) (third f)) =
      (2:ℂ) • moment (Spins T) := count_both u v spinZ
  rw [h,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  unfold K
  module

theorem field_shift (J h : ℝ) :
    H u v J h = (J:ℂ) • K u v + (polarized T J : ℂ) • (1 : Operator (Spins T))
      + ((3*J-h : ℝ):ℂ) • moment (Spins T) := by
  rw [H,exchange_expansion,polarized]
  push_cast
  module

theorem saturation (J : ℝ) :
    H u v J (3*J) = (J:ℂ) • K u v + (polarized T J : ℂ) • (1 : Operator (Spins T)) := by
  rw [field_shift,sub_self,Complex.ofReal_zero,zero_smul,add_zero]

theorem K_nonneg (ψ : Vec (Spins T)) : 0 ≤ form (K u v) ψ := by
  rw [K,form_sum]
  exact sum_nonneg fun _ _ => penalty_nonneg _ _ _ ψ

theorem shift_form (J h : ℝ) (ψ : Vec (Spins T)) :
    form (H u v J h) ψ = J * form (K u v) ψ + polarized T J * size ψ +
      (3*J-h) * form (moment (Spins T)) ψ := by
  rw [field_shift,form_add,form_add,form_smul,form_smul _ (3*J-h),form_eigen
    (show ((polarized T J : ℂ) • (1 : Operator (Spins T))) ψ =
      (polarized T J : ℂ) • ψ from rfl)]

end Kagome.Plateau
