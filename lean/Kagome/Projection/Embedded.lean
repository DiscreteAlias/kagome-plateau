import Kagome.Projection.Gap
import Kagome.Projection.Terms

/-! The orthogonal projector of the selected face sum, including all
exterior degeneracies. The exterior need not itself carry a Hamiltonian. -/
set_option autoImplicit false
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Finset

variable {V E F W : Type} [DecidableEq W] [Fintype E] [DecidableEq E] [Fintype F]
  (i : E ↪ W) (P : Patch V E F)

noncomputable def projection : Op W := extendOp i (kernelProj P)

theorem slice_projection (t : Exterior i) (ψ : State W) :
    slice i t (projection i P ψ) = kernelProj P (slice i t ψ) :=
  slice_extend i t _ ψ

theorem projection_zero (ψ : State W) : selected i P (projection i P ψ) = 0 := by
  apply slice_ext i
  intro t
  rw [slice_selected,slice_projection,kernelProj_zero,map_zero]

theorem projection_fixed (ψ : State W) :
    projection i P ψ = ψ ↔ selected i P ψ = 0 := by
  constructor
  · intro h
    exact h ▸ projection_zero i P ψ
  · intro h
    apply slice_ext i
    intro t
    rw [slice_projection,kernelProj_fixed,← slice_selected,h,map_zero]

theorem projection_idempotent :
    projection i P * projection i P = projection i P :=
  LinearMap.ext fun ψ => (projection_fixed i P _).mpr (projection_zero i P ψ)

theorem projection_range :
    LinearMap.range (projection i P) = LinearMap.ker (selected i P) := by
  ext ψ
  constructor
  · rintro ⟨φ,rfl⟩
    exact projection_zero i P φ
  · exact fun h => ⟨ψ,(projection_fixed i P ψ).mpr h⟩

/-- Repeat a local vector on every exterior. Used only to lift witnesses. -/
noncomputable def repeatState (φ : State E) : State W := fun w => φ (inside i w)

omit [DecidableEq E] in
theorem slice_repeat (t : Exterior i) (φ : State E) : slice i t (repeatState i φ) = φ := by
  funext s
  rw [slice_apply,repeatState,inside_join]

/-- Exact spectral correspondence for the selected operator, not the full host. -/
theorem selected_eigen_iff (z : ℂ) :
    (∃ ψ : State W, ψ ≠ 0 ∧ selected i P ψ = z • ψ) ↔
      ∃ φ : State E, φ ≠ 0 ∧ K P φ = z • φ := by
  constructor
  · rintro ⟨ψ,nz,h⟩
    have ex : ∃ t, slice i t ψ ≠ 0 := by
      by_contra! hn
      exact nz (slice_ext i (fun t => by rw [hn,map_zero]))
    obtain ⟨t,ht⟩ := ex
    exact ⟨_,ht,by rw [← slice_selected,h,map_smul]⟩
  · rintro ⟨φ,nz,h⟩
    refine ⟨repeatState i φ,?_,?_⟩
    · intro eq
      apply nz
      rw [← slice_repeat i (outside i ∅) φ,eq,map_zero]
    · apply slice_ext i
      intro t
      rw [slice_selected,map_smul,slice_repeat,h]

theorem selected_first (h : ∃ ψ, K P ψ ≠ 0) :
    IsLeast {μ : ℝ | 0 < μ ∧ ∃ ψ : State W, ψ ≠ 0 ∧ selected i P ψ = (μ : ℂ) • ψ}
      (gap P) := by
  simp_rw [selected_eigen_iff]
  exact gap_first P h

variable [Fintype W]

theorem projection_hermitian : Hermitian (projection i P) :=
  extend_hermitian i (kernelProj_hermitian P)

theorem residual_orthogonal (ψ φ : State W) (h : selected i P φ = 0) :
    bra φ (ψ - projection i P ψ) = 0 := by
  rw [map_sub,projection_hermitian i P φ ψ,(projection_fixed i P φ).mpr h,sub_self]

theorem embedded_residual (ψ : State W) :
    gap P * mass (ψ - projection i P ψ) ≤ cost i ψ P := by
  rw [split_mass i,split_cost,mul_sum]
  apply sum_le_sum
  intro t _
  rw [map_sub,slice_projection]
  exact patch_residual P _

theorem embedded_kernel (ψ : State W) : cost i ψ P = 0 ↔ selected i P ψ = 0 := by
  constructor
  · intro h
    rw [split_cost,sum_eq_zero_iff_of_nonneg (fun _ _ => weight_nonneg _ _)] at h
    apply slice_ext i
    intro t
    rw [slice_selected,map_zero]
    exact cancels_kernel (weight_zero (h t (mem_univ _)))
  · intro h
    apply Complex.ofReal_injective
    rw [← selected_gram,h,map_zero,Complex.ofReal_zero]

end Kagome.Projection
