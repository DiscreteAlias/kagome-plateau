import Kagome.Plateau.Eigenspace

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Uniform bounds for cutting a bond and omitting a spin field.
The coarse constants are sufficient for a vanishing boundary fraction. -/
variable {E : Type} [DecidableEq E] [Fintype E] (i j : E) (ψ : Vec E)

omit [DecidableEq E] in
theorem diagonal_limit {B : Operator E}
    (h : ∀ w, |(B ψ w).re| ≤ |(ψ w).re| ∧ |(B ψ w).im| ≤ |(ψ w).im|) :
    |form B ψ| ≤ size ψ := by
  rw [form,Complex.re_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro w _
  rw [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add,
    Complex.normSq_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (h w).1 (abs_nonneg _)).trans_eq (abs_mul_abs_self _)
  · exact (mul_le_mul_of_nonneg_left (h w).2 (abs_nonneg _)).trans_eq (abs_mul_abs_self _)

omit [Fintype E] in
theorem z_contract (w : Finset E) :
    |(spinZ i ψ w).re| ≤ |(ψ w).re| ∧ |(spinZ i ψ w).im| ≤ |(ψ w).im| := by
  rw [z_apply]
  split <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  all_goals constructor <;> first
    | exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
    | rw [abs_le]; constructor <;>
      first | linarith only [le_abs_self (ψ w).re,neg_le_abs (ψ w).re]
            | linarith only [le_abs_self (ψ w).im,neg_le_abs (ψ w).im]

theorem z_limit : |form (spinZ i) ψ| ≤ size ψ :=
  diagonal_limit ψ (z_contract i ψ)

theorem raise_limit : size (raise i ψ) ≤ size ψ := by
  have eq : form (num i) ψ = size (raise i ψ) := by
    rw [form,num,Module.End.mul_apply,adjoint]
    simp only [Complex.star_def,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_sum,
      Complex.ofReal_re,size]
  rw [← eq]
  refine (le_abs_self _).trans (diagonal_limit _ ?_)
  intro w
  rw [num_apply]
  split <;> simp

theorem pair_limit : |form (num i * num j) ψ| ≤ size ψ := by
  apply diagonal_limit
  intro w
  rw [Module.End.mul_apply,num_apply,num_apply]
  split_ifs <;> simp

theorem cross_limit (x y : ℂ) :
    |(star x * y).re| ≤ (Complex.normSq x + Complex.normSq y)/2 := by
  have l := Complex.normSq_nonneg (y+x)
  have r := Complex.normSq_nonneg (y-x)
  rw [Complex.normSq_add] at l
  rw [Complex.normSq_sub] at r
  rw [Complex.star_def,mul_comm,abs_le]
  constructor <;> linarith

theorem hop_limit : |form (lower i * raise j) ψ| ≤ size ψ := by
  rw [form,Module.End.mul_apply,adjoint,Complex.re_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (fun w _ => cross_limit (raise i ψ w) (raise j ψ w)))
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  rw [← div_eq_mul_inv]
  change (size (raise i ψ) + size (raise j ψ))/2 ≤ size ψ
  linarith only [raise_limit i ψ,raise_limit j ψ]

theorem bond_limit : |form (bond i j) ψ| ≤ 2 * size ψ := by
  have zz : |form (spinZ i * spinZ j) ψ| ≤ size ψ :=
    diagonal_limit ψ fun w =>
      ⟨(z_contract i (spinZ j ψ) w).1.trans (z_contract j ψ w).1,
        (z_contract i (spinZ j ψ) w).2.trans (z_contract j ψ w).2⟩
  rw [bond,form_add,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,form_smul,form_add]
  rw [abs_le] at zz ⊢
  have s := abs_le.mp (hop_limit i j ψ)
  have t := abs_le.mp (hop_limit j i ψ)
  constructor <;> linarith only [zz,s,t]

end Kagome.Plateau
