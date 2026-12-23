import Kagome.Projection.Sector

/-! One rectangle, arbitrary spin labels, arbitrary spectator spins.
The event is specified by disjoint dual routes in the original grid. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Kagome.Span.Grid Finset

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)

include hm hn in
theorem grid_active : ∃ ψ, K (grid m n) ψ ≠ 0 := by
  let e := diag (⟨0,hm⟩ : Fin m) (⟨0,hn⟩ : Fin n)
  refine ⟨ket {e},?_⟩
  rw [Ne,ket_kernel _ (gridRegular hm hn)]
  exact singleton_ne_empty _

include hm hn in
theorem gap_pos : 0 < gap (grid m n) :=
  (gap_attained _ (grid_active hm hn)).1

variable {W : Type} [DecidableEq W] (i : Edge m n ↪ W)

include hm hn in
theorem grid_first :
    IsLeast {μ : ℝ | 0 < μ ∧ ∃ ψ : State W, ψ ≠ 0 ∧ selected i (grid m n) ψ = (μ : ℂ) • ψ}
      (gap (grid m n)) :=
  selected_first i _ (grid_active hm hn)

def Routable (w : Finset W) : Prop :=
  ∃ r, Routing (grid m n) (listed (inside i w)) r

include hm hn in
theorem embedded_support (w : Finset W) :
    (∃ ψ : State W, selected i (grid m n) ψ = 0 ∧ ψ w ≠ 0) ↔ Routable i w := by
  rw [Routable,← gridKernel hm hn]
  constructor
  · rintro ⟨ψ,h,nz⟩
    refine ⟨slice i (outside i w) ψ,?_,?_⟩
    · rw [← slice_selected,h,map_zero]
    · rwa [slice_apply,join_split]
  · rintro ⟨φ,h,nz⟩
    refine ⟨repeatState i φ,?_,nz⟩
    apply slice_ext i
    intro t
    rw [slice_selected,slice_repeat,h,map_zero]

include hm hn in
theorem sector_support (w : Finset W) :
    (∃ ψ : State W, Sector w.card ψ ∧ selected i (grid m n) ψ = 0 ∧ ψ w ≠ 0) ↔
      Routable i w := by
  rw [← embedded_support hm hn]
  constructor
  · rintro ⟨ψ,_,h,nz⟩
    exact ⟨ψ,h,nz⟩
  · rintro ⟨ψ,h,nz⟩
    refine ⟨project w.card ψ,project_sector _ _,?_,?_⟩
    · rw [selected_conserves,h,map_zero]
    · rwa [project_apply,if_pos rfl]

/-- The guide's I at this placement, defined by the geometric test. -/
noncomputable def failure (w : Finset W) : ℝ := by
  classical
  exact if Routable i w then 0 else 1

theorem failure_zero (w : Finset W) : failure i w = 0 ↔ Routable i w := by
  classical
  simp [failure]

theorem failure_one (w : Finset W) : failure i w = 1 ↔ ¬ Routable i w := by
  classical
  simp [failure]

theorem failure_bounds (w : Finset W) : 0 ≤ failure i w ∧ failure i w ≤ 1 := by
  unfold failure
  split <;> norm_num

include hm hn in
theorem failure_iff (w : Finset W) :
    failure i w = 1 ↔ ∀ ψ : State W, selected i (grid m n) ψ = 0 → ψ w = 0 := by
  rw [failure_one,← embedded_support hm hn]
  simp

include hm hn in
theorem projection_vanishes (ψ : State W) (w : Finset W) (h : failure i w ≠ 0) :
    projection i (grid m n) ψ w = 0 := by
  by_contra nz
  exact h ((failure_zero i w).mpr ((embedded_support hm hn i w).mp
    ⟨_,projection_zero i _ ψ,nz⟩))

variable [Fintype W]

/-- An unnormalized mass. It is a Born probability when mass ψ = 1. -/
noncomputable def failureMass (ψ : State W) : ℝ :=
  ∑ w, Complex.normSq (ψ w) * failure i w

include hm hn in
theorem failure_le_residual (ψ : State W) :
    failureMass i ψ ≤ mass (ψ - projection i (grid m n) ψ) := by
  apply sum_le_sum
  intro w _
  by_cases h : failure i w = 0
  · rw [h,mul_zero]
    exact Complex.normSq_nonneg _
  rw [Pi.sub_apply,projection_vanishes hm hn i ψ w h,sub_zero]
  exact mul_le_of_le_one_right (Complex.normSq_nonneg _) (failure_bounds i w).2

include hm hn in
theorem failure_bound (ψ : State W) :
    gap (grid m n) * failureMass i ψ ≤ cost i ψ (grid m n) :=
  (mul_le_mul_of_nonneg_left (failure_le_residual hm hn i ψ) (gap_pos hm hn).le).trans
    (embedded_residual i _ ψ)

include hm hn in
theorem physical_rectangle {J : ℝ} (hJ : 0 < J) (ψ : State W) :
    failureMass i ψ ≤ (bra ψ (selectedH i (grid m n) J ψ -
      (pol (Triangle m n) J : ℂ) • ψ)).re / (J * gap (grid m n)) := by
  rw [selected_energy,le_div_iff₀ (mul_pos hJ (gap_pos hm hn)),mul_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (failure_bound hm hn i ψ) hJ.le

end Kagome.Projection
