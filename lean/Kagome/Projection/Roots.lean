import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! An integer characteristic polynomial with zero roots. Its trailing
coefficient, rather than its determinant, controls every nonzero root. -/
set_option autoImplicit false
namespace Kagome.Projection
open Polynomial Finset

theorem trailing_linear (z : ℂ) :
    ‖(X - C z).trailingCoeff‖ = if z = 0 then 1 else ‖z‖ := by
  by_cases e : z = 0
  · rw [if_pos e,e,map_zero,sub_zero,trailingCoeff,natTrailingDegree_X,coeff_X_one,norm_one]
  · have h : (X - C z).coeff 0 ≠ 0 := by simp [e]
    have t := Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero h)
    simp [trailingCoeff,t,e]

theorem trailing_product {ι : Type} (s : Finset ι) (p : ι → Polynomial ℂ) :
    (∏ i ∈ s, p i).trailingCoeff = ∏ i ∈ s, (p i).trailingCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trailingCoeff]
  | insert i s h ih => rw [prod_insert h,prod_insert h,trailingCoeff_mul,ih]

theorem integer_trailing {p : Polynomial ℂ} (nz : p ≠ 0)
    (h : ∃ q : Polynomial ℤ, p = q.map (Int.castRingHom ℂ)) : 1 ≤ ‖p.trailingCoeff‖ := by
  have ne := trailingCoeff_nonzero_iff_nonzero.mpr nz
  have cast : ∃ z : ℤ, p.trailingCoeff = (z : ℂ) := by
    obtain ⟨q,rfl⟩ := h
    unfold trailingCoeff
    rw [coeff_map]
    exact ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := cast
  rw [hz,Complex.norm_intCast]
  have hn : z ≠ 0 := fun e => ne (by rw [hz,e,Int.cast_zero])
  exact_mod_cast Int.one_le_abs hn

theorem root_bound {ι : Type} [Fintype ι] [DecidableEq ι] {p : Polynomial ℂ} (nz : p ≠ 0)
    (integers : ∃ q : Polynomial ℤ, p = q.map (Int.castRingHom ℂ))
    (r : ι → ℂ) (split : p = ∏ i, (X - C (r i)))
    {B : ℝ} (big : 1 ≤ B) (cap : ∀ i, ‖r i‖ ≤ B) {z : ℂ} (ne : z ≠ 0)
    (root : p.IsRoot z) : 1 ≤ ‖z‖ * B ^ (Fintype.card ι - 1) := by
  have lo := integer_trailing nz integers
  rw [split,trailing_product,norm_prod] at lo
  rw [IsRoot,split,eval_prod,Finset.prod_eq_zero_iff] at root
  obtain ⟨i,hi,hz⟩ := root
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hz
  rw [← mul_prod_erase _ _ hi,trailing_linear,← hz,if_neg ne] at lo
  apply lo.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have per (j : ι) : ‖(X - C (r j)).trailingCoeff‖ ≤ B := by
    rw [trailing_linear]
    split
    · exact big
    · exact cap _
  have t := prod_le_prod (s := univ.erase i) (fun _ _ => norm_nonneg _) (fun j _ => per j)
  rwa [prod_const,card_erase_of_mem hi,card_univ] at t

theorem basis_charpoly {ι X₀ : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X₀] [Module ℂ X₀] [FiniteDimensional ℂ X₀]
    (A : Module.End ℂ X₀) (b : Module.Basis ι ℂ X₀) (z : ι → ℂ)
    (h : ∀ i, A (b i) = z i • b i) :
    A.charpoly = ∏ i, (X - C (z i)) := by
  have mat : LinearMap.toMatrix b b A = Matrix.diagonal z := by
    ext i j
    rw [LinearMap.toMatrix_apply,h,map_smul,b.repr_self]
    by_cases he : i = j
    · subst i
      simp
    · simp [he]
  rw [← LinearMap.charpoly_toMatrix A b,mat,Matrix.charpoly_diagonal]

end Kagome.Projection
