import Kagome.Plateau.Triangle

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Direct positivity and the saturation reference from the spin coordinates. -/
variable {E : Type} [DecidableEq E] [Fintype E] (i j k : E)

theorem adjoint (ψ φ : Vec E) :
    (∑ w, star (ψ w) * lower i φ w) = ∑ s, star (raise i ψ s) * φ s := by
  have left (w : Finset E) : star (ψ w) * lower i φ w =
      if i ∈ w then star (ψ w) * φ (w.erase i) else 0 := by
    rw [lower_apply]; split <;> simp
  have right (w : Finset E) : star (raise i ψ w) * φ w =
      if i ∉ w then star (ψ (insert i w)) * φ w else 0 := by
    by_cases h : i ∈ w <;> simp [raise_apply,h]
  simp_rw [left,right]
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun w _ => w.erase i) (fun w _ => insert i w) ?_ ?_ ?_ ?_ ?_
  · intro w _; simp
  · intro w _; simp
  · intro w h; exact insert_erase (mem_filter.mp h).2
  · intro w h; exact erase_insert (mem_filter.mp h).2
  · intro w h; rw [insert_erase (mem_filter.mp h).2]

theorem gram3 (ψ : Vec E) :
    form (lower3 i j k * raise3 i j k) ψ = size (raise3 i j k ψ) := by
  let φ := raise3 i j k ψ
  have h : (∑ w, star (ψ w) * lower3 i j k φ w) =
      ∑ w, star (raise3 i j k ψ w) * φ w := by
    simp only [lower3,raise3,LinearMap.add_apply,Pi.add_apply,star_add,add_mul,mul_add,
      sum_add_distrib,adjoint]
  have self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) :=
    Complex.normSq_eq_conj_mul_self.symm
  change (∑ w, star (ψ w) * lower3 i j k φ w).re = size φ
  rw [h]
  change (∑ w, star (φ w) * φ w).re = _
  simp only [self,← Complex.ofReal_sum,Complex.ofReal_re,size]

theorem pair_nonneg (ψ : Vec E) : 0 ≤ form (num i * num j) ψ := by
  rw [form,Complex.re_sum]
  apply sum_nonneg
  intro w _
  rw [Module.End.mul_apply,num_apply,num_apply]
  split_ifs
  · rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  all_goals simp

theorem penalty_nonneg (ψ : Vec E) : 0 ≤ form (penalty i j k) ψ := by
  rw [penalty,form_add,form_add,form_add,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    form_smul,gram3]
  exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Complex.normSq_nonneg _))
    (add_nonneg (add_nonneg (pair_nonneg _ _ _) (pair_nonneg _ _ _)) (pair_nonneg _ _ _))

omit [DecidableEq E] in
theorem form_sum {I : Type} [Fintype I] (A : I → Operator E) (ψ : Vec E) :
    form (∑ i, A i) ψ = ∑ i, form (A i) ψ := by
  simp only [form,LinearMap.sum_apply,sum_apply,mul_sum,← Complex.re_sum]
  rw [sum_comm]

end Kagome.Plateau
