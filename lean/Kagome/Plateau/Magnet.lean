import Kagome.Plateau.Positive

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Total magnetization is diagonal in the physical word basis. -/
variable {E : Type} [DecidableEq E] [Fintype E]

noncomputable def moment (E : Type) [Fintype E] [DecidableEq E] : Operator E :=
  ∑ i, spinZ i

noncomputable def spinValue (E : Type) [Fintype E] (k : ℕ) : ℝ :=
  (Fintype.card E : ℝ)/2 - k

theorem moment_preserves : Preserves (moment E) := sum_pres _ z_preserves

theorem moment_apply (ψ : Vec E) (w : Finset E) :
    moment E ψ w = (spinValue E w.card : ℂ) * ψ w := by
  rw [moment,LinearMap.sum_apply,sum_apply]
  simp only [z_apply,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have h : ∑ i : E, (if i ∈ w then ψ w else 0) = (w.card : ℂ) * ψ w := by
    rw [← sum_filter]
    simp
  rw [h,spinValue]
  push_cast
  ring

theorem moment_eigen {k : ℕ} {ψ : Vec E} (p : Pure k ψ) :
    moment E ψ = (spinValue E k : ℂ) • ψ := by
  funext w
  rw [moment_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : w.card = k
  · rw [h]
  · rw [p w h,mul_zero,mul_zero]

theorem moment_form {k : ℕ} {ψ : Vec E} (p : Pure k ψ) (n : size ψ = 1) :
    form (moment E) ψ = spinValue E k := by
  rw [form_eigen (moment_eigen p),n,mul_one]

noncomputable def fraction (ψ : Vec E) : ℝ :=
  form (moment E) ψ / ((Fintype.card E : ℝ)/2)

theorem ratio {k : ℕ} {ψ : Vec E} (p : Pure k ψ) (n : size ψ = 1)
    (sites : Fintype.card E = 9*k) (pos : 0 < Fintype.card E) : fraction ψ = 7/9 := by
  have c : (0:ℝ) < (Fintype.card E : ℝ)/2 := half_pos (Nat.cast_pos.mpr pos)
  rw [fraction,moment_form p n,spinValue,div_eq_iff c.ne',sites]
  push_cast
  ring

omit [DecidableEq E] in
theorem measured {k : ℕ} {ψ : Vec E} (p : Pure k ψ) (n : size ψ = 1) :
    ∑ w ∈ (univ.filter fun w : Finset E => w.card = k), Complex.normSq (ψ w) = 1 := by
  rw [← n,size]
  exact sum_subset (filter_subset _ _) fun w hw hn => by
    have h : w.card ≠ k := fun e => hn (mem_filter.mpr ⟨hw,e⟩)
    rw [p w h,Complex.normSq_zero]

end Kagome.Plateau
