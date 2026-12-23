import Kagome.Projection.Host

/-! Distinguish the diagonal forbidden-word test from the complement of
the ground-space projector. The former can be strictly smaller. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Kagome.Span.Grid Finset

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
  {W : Type} [DecidableEq W] (i : Edge m n ↪ W)

noncomputable def forbidden : Op W where
  toFun ψ w := (failure i w : ℂ) * ψ w
  map_add' _ _ := by funext w; simp [mul_add]
  map_smul' _ _ := by funext w; simp [mul_left_comm]

theorem forbidden_apply (ψ : State W) (w : Finset W) :
    forbidden i ψ w = (failure i w : ℂ) * ψ w := rfl

theorem forbidden_idempotent : forbidden i * forbidden i = forbidden i := by
  apply LinearMap.ext
  intro ψ
  funext w
  by_cases h : Routable i w
  · simp only [Module.End.mul_apply,forbidden_apply,(failure_zero i w).mpr h,
      Complex.ofReal_zero,zero_mul]
  · simp only [Module.End.mul_apply,forbidden_apply,(failure_one i w).mpr h,
      Complex.ofReal_one,one_mul]

include hm hn in
theorem forbidden_kills : forbidden i * projection i (grid m n) = 0 := by
  apply LinearMap.ext
  intro ψ
  funext w
  rw [Module.End.mul_apply,forbidden_apply]
  by_cases h : failure i w = 0
  · rw [h,Complex.ofReal_zero,zero_mul]; rfl
  · rw [projection_vanishes hm hn i ψ w h,mul_zero]; rfl

variable [Fintype W]

theorem forbidden_hermitian : Hermitian (forbidden i) := by
  intro ψ φ
  apply sum_congr rfl
  intro w _
  simp only [forbidden_apply,map_mul,Complex.conj_ofReal]
  ring

theorem forbidden_expectation (ψ : State W) :
    bra ψ (forbidden i ψ) = (failureMass i ψ : ℂ) := by
  rw [failureMass,cast_sum]
  apply sum_congr rfl
  intro w _
  rw [forbidden_apply,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
  ring

theorem residual_expectation (ψ : State W) :
    bra ψ (ψ - projection i (grid m n) ψ) =
      (mass (ψ - projection i (grid m n) ψ) : ℂ) := by
  let y := ψ - projection i (grid m n) ψ
  have h : bra (projection i (grid m n) ψ) y = 0 :=
    residual_orthogonal i _ ψ _ (projection_zero i _ ψ)
  have eq : ψ = projection i (grid m n) ψ + y := (add_sub_cancel _ _).symm
  change bra ψ y = (mass y : ℂ)
  conv_lhs => arg 1; rw [eq]
  rw [bra_add,h,zero_add,bra_self]

include hm hn in
theorem operator_order (ψ : State W) :
    mean (forbidden i) ψ ≤ mean (1 - projection i (grid m n)) ψ ∧
      mean (1 - projection i (grid m n)) ψ ≤ mean (selected i (grid m n)) ψ / gap (grid m n) := by
  simp only [mean,LinearMap.sub_apply,Module.End.one_apply,forbidden_expectation,
    residual_expectation,selected_gram,Complex.ofReal_re]
  exact ⟨failure_le_residual hm hn i ψ,
    (le_div_iff₀ (gap_pos hm hn)).mpr (by rw [mul_comm]; exact embedded_residual i _ ψ)⟩

include hm hn in
theorem probability_le_one {ψ : State W} (unit : mass ψ = 1) : failureMass i ψ ≤ 1 := by
  apply (failure_le_residual hm hn i ψ).trans
  rw [← unit]
  exact (le_add_of_nonneg_left (mass_nonneg (projection i (grid m n) ψ))).trans_eq
    (mass_split_projection i _ ψ).symm

include hm hn in
theorem inside_host {U A : Type} [Fintype A] {H : Patch U W A}
    (c : Chart (grid m n) H) (ψ : State W) :
    failureMass c.site ψ ≤ weight H ψ / gap (grid m n) := by
  rw [le_div_iff₀ (gap_pos hm hn),mul_comm]
  exact (failure_bound hm hn c.site ψ).trans (cost_le_host c ψ)

end Kagome.Projection
