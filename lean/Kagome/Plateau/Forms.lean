import Kagome.Plateau.Slices
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Complex.BigOperators

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Sector forms on an arbitrary finite spin set. -/
abbrev Vec (E : Type) := Finset E → ℂ
abbrev Operator (E : Type) := Module.End ℂ (Vec E)

variable {E : Type} [Fintype E]
noncomputable def size (ψ : Vec E) : ℝ := ∑ w, Complex.normSq (ψ w)

noncomputable def form (A : Operator E) (ψ : Vec E) : ℝ :=
  (∑ w, star (ψ w) * A ψ w).re

def Pure (k : ℕ) (ψ : Vec E) := ∀ w : Finset E, w.card ≠ k → ψ w = 0
def Preserves (A : Operator E) := ∀ {k : ℕ} {ψ : Vec E}, Pure k ψ → Pure k (A ψ)

omit [Fintype E] in
theorem pure_piece (ψ : Vec E) (k : ℕ) : Pure k (piece ψ k) := support ψ k

theorem size_pos {ψ : Vec E} (nz : ψ ≠ 0) : 0 < size ψ := by
  have pos (w : Finset E) (_ : w ∈ (univ : Finset (Finset E))) :
      0 ≤ Complex.normSq (ψ w) := Complex.normSq_nonneg _
  refine lt_of_le_of_ne (sum_nonneg pos) ?_
  intro h
  apply nz
  funext w
  exact Complex.normSq_eq_zero.mp (all_zero univ _ pos h.symm w (mem_univ _))

theorem size_split (ψ : Vec E) : ∑ k ∈ levels E, size (piece ψ k) = size ψ := by
  unfold size
  rw [by_level (fun k w => Complex.normSq (piece ψ k w)) (fun k w h => by
    simp [support ψ k w h])]
  simp_rw [here]

theorem output_at {A : Operator E} (ha : Preserves A) (ψ : Vec E) (w : Finset E) :
    A (piece ψ w.card) w = A ψ w := by
  conv => rhs; rw [← sum_piece ψ,map_sum,sum_apply]
  exact (sum_eq_single_of_mem w.card (contains w)
    (fun k _ h => ha (pure_piece ψ k) w (Ne.symm h))).symm

theorem form_split {A : Operator E} (ha : Preserves A) (ψ : Vec E) :
    ∑ k ∈ levels E, form A (piece ψ k) = form A ψ := by
  unfold form
  rw [← Complex.re_sum,by_level (fun k w => star (piece ψ k w) * A (piece ψ k) w)
    (fun k w h => by simp [support ψ k w h])]
  simp_rw [here,output_at ha]

theorem size_scale (c : ℂ) (ψ : Vec E) : size (c • ψ) = Complex.normSq c * size ψ := by
  simp only [size,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,mul_sum]

theorem form_scale (A : Operator E) (c : ℂ) (ψ : Vec E) :
    form A (c • ψ) = Complex.normSq c * form A ψ := by
  have he (x y : ℂ) : star (c*x) * (c*y) = (Complex.normSq c : ℂ) * (star x * y) := by
    rw [star_mul,Complex.normSq_eq_conj_mul_self,Complex.star_def]
    ring
  simp only [form,map_smul,Pi.smul_apply,smul_eq_mul,he,← mul_sum,Complex.re_ofReal_mul]

noncomputable def unitFactor (ψ : Vec E) : ℂ := (↑(Real.sqrt (size ψ)) : ℂ)⁻¹

theorem factor_size {ψ : Vec E} (nz : ψ ≠ 0) :
    Complex.normSq (unitFactor ψ) = (size ψ)⁻¹ := by
  rw [unitFactor,Complex.normSq_inv,Complex.normSq_ofReal,Real.mul_self_sqrt (size_pos nz).le]

theorem normalized {ψ : Vec E} (nz : ψ ≠ 0) : size (unitFactor ψ • ψ) = 1 := by
  rw [size_scale,factor_size nz,inv_mul_cancel₀ (size_pos nz).ne']

omit [Fintype E] in
theorem pure_scale {k : ℕ} {ψ : Vec E} (h : Pure k ψ) (c : ℂ) : Pure k (c • ψ) := by
  intro w hw
  simp [h w hw]

theorem form_eigen {A : Operator E} {ψ : Vec E} {e : ℝ} (h : A ψ = (e : ℂ) • ψ) :
    form A ψ = e * size ψ := by
  have prod (x : ℂ) : star x * ((e : ℂ) * x) = (e : ℂ) * ↑(Complex.normSq x) := by
    rw [Complex.normSq_eq_conj_mul_self,Complex.star_def]
    ring
  simp only [form,h,Pi.smul_apply,smul_eq_mul,prod,← mul_sum,← Complex.ofReal_sum,
    ← Complex.ofReal_mul,Complex.ofReal_re,size]

end Kagome.Plateau
