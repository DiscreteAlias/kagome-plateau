import Kagome.Projection.Bulk
import Kagome.Projection.Explicit

/-! The probability estimate of §2.2 with its explicit common constant.
For general shapes the event refers directly to kernel support.
Only the rectangular specialization uses the disjoint-route theorem. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Kagome.Span.Grid Finset

variable {V E F W : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq W]
  (P : Patch V E F) (i : E ↪ W) {L : ℕ}

noncomputable def inadmissible (w : Finset W) : ℝ := by
  classical
  exact if ∃ φ, K P φ = 0 ∧ φ (inside i w) ≠ 0 then 0 else 1

theorem inadmissible_le (w : Finset W) : inadmissible P i w ≤ 1 := by
  unfold inadmissible
  split <;> norm_num

theorem inadmissible_zero (ψ : State W) (w : Finset W) (h : inadmissible P i w ≠ 0) :
    projection i P ψ w = 0 := by
  by_contra nz
  apply h
  unfold inadmissible
  exact if_pos ⟨_,kernelProj_zero P (slice i (outside i w) ψ),nz⟩

theorem rectangular_event {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (j : Edge m n ↪ W) (w : Finset W) : inadmissible (grid m n) j w = failure j w := by
  classical
  unfold inadmissible failure Routable
  simp_rw [gridKernel hm hn]

variable [Fintype W]

theorem sized_residual (hl : 0 < L) (he : Fintype.card E ≤ L) (hf : Fintype.card F ≤ L)
    (ψ : State W) : floorGap L * mass (ψ - projection i P ψ) ≤ cost i ψ P := by
  by_cases active : ∃ φ, K P φ ≠ 0
  · exact (mul_le_mul_of_nonneg_right (gap_floor P active hl he hf) (mass_nonneg _)).trans
      (embedded_residual i P ψ)
  push Not at active
  have z : selected i P ψ = 0 := by
    apply slice_ext i
    intro t
    rw [slice_selected,active,map_zero]
  rw [(projection_fixed i P ψ).mpr z,sub_self,(mass_zero _).mpr rfl,mul_zero,
    (embedded_kernel i P ψ).mpr z]

theorem sized_single (hl : 0 < L) (he : Fintype.card E ≤ L) (hf : Fintype.card F ≤ L)
    (ψ : State W) :
    floorGap L * (∑ w, Complex.normSq (ψ w) * inadmissible P i w) ≤ cost i ψ P := by
  apply le_trans _ (sized_residual P i hl he hf ψ)
  apply mul_le_mul_of_nonneg_left _ (floor_pos hl).le
  apply sum_le_sum
  intro w _
  by_cases h : inadmissible P i w = 0
  · rw [h,mul_zero]
    exact Complex.normSq_nonneg _
  rw [Pi.sub_apply,inadmissible_zero P i ψ w h,sub_zero]
  exact mul_le_of_le_one_right (Complex.normSq_nonneg _) (inadmissible_le P i w)

section Mixed

variable {T U A : Type} [Fintype T] [Fintype A] [DecidableEq A]
  {H : Patch U W A} {Y S B : T → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
  [∀ x, Fintype (B x)] {D : ∀ x, Patch (Y x) (S x) (B x)} (c : ∀ x, Chart (D x) H)
  (hl : 0 < L) (he : ∀ x, Fintype.card (S x) ≤ L) (hf : ∀ x, Fintype.card (B x) ≤ L)
  (counts : ∀ a, ∑ x, occurs (c x) a ≤ (L : ℝ))

/-- Even the spin and face types may depend on the placement. -/
noncomputable def mixedData (ψ : State W) :
    Guide.SpectralData (Finset W) T A ψ (fun w x => inadmissible (D x) (c x).site w)
      ((L : ℝ) / floorGap L) (weight H ψ) where
  g := floorGap L
  L := L
  projection x := projection (c x).site (D x) ψ
  occurrences x := occurs (c x)
  faceEnergy := hostFace H ψ
  gap_pos := floor_pos hl
  ratio := (div_mul_cancel₀ _ (floor_pos hl).ne').symm.le
  energy := rfl
  positive _ := face_nonneg _ _ _ _
  nonnegative x := occurs_nonneg (c x)
  overlap := counts
  bounded w x := inadmissible_le (D x) (c x).site w
  vanishes w x := inadmissible_zero (D x) (c x).site ψ w
  residual x := (sized_residual (D x) (c x).site hl (he x) (hf x) ψ).trans_eq
    (chart_cost (c x) ψ)

include hl he hf counts in
theorem paper_patch (ψ : State W) :
    Guide.meanCount (fun w => Complex.normSq (ψ w))
      (fun w x => inadmissible (D x) (c x).site w) ≤
        ((L : ℝ) / floorGap L) * weight H ψ :=
  Guide.patch (mixedData c hl he hf counts ψ)

end Mixed

theorem site_count (m n : ℕ) : Fintype.card (Edge m n) = 3*m*n + m + n := by
  simp only [Edge,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

theorem triangle_count (m n : ℕ) : Fintype.card (Triangle m n) = 2*m*n := by
  simp only [Triangle,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

theorem explicit_rectangle {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (j : Edge m n ↪ W) (ψ : State W) :
    floorGap (3*m*n + m + n) * failureMass j ψ ≤ cost j ψ (grid m n) := by
  have he := (site_count m n).le
  have hf : Fintype.card (Triangle m n) ≤ 3*m*n + m + n := by
    rw [triangle_count, mul_assoc,mul_assoc 3]
    omega
  have h := sized_single (grid m n) j (by omega) he hf ψ
  simp_rw [rectangular_event hm hn] at h
  exact h

/-- Dimensions can vary arbitrarily with the center. Here L bounds the
number of spins in each rectangle and the total multiplicity of every face. -/
theorem mixed_rectangles {T U A : Type} [Fintype T] [Fintype A] [DecidableEq A]
    {H : Patch U W A} {m n : T → ℕ} (hm : ∀ x, 0 < m x) (hn : ∀ x, 0 < n x)
    (c : ∀ x, Chart (grid (m x) (n x)) H) (hl : 0 < L)
    (size : ∀ x, 3*m x*n x + m x + n x ≤ L)
    (counts : ∀ a, ∑ x, occurs (c x) a ≤ (L : ℝ)) (ψ : State W) :
    (∑ x, failureMass (c x).site ψ) ≤ ((L : ℝ) / floorGap L) * weight H ψ := by
  have he (x) : Fintype.card (Edge (m x) (n x)) ≤ L := (site_count _ _).le.trans (size x)
  have hf (x) : Fintype.card (Triangle (m x) (n x)) ≤ L := by
    apply le_trans _ (size x)
    rw [triangle_count,mul_assoc,mul_assoc 3]
    omega
  have h := paper_patch c hl he hf counts ψ
  have replace (w : Finset W) (x : T) := rectangular_event (hm x) (hn x) (c x).site w
  simp_rw [Guide.meanCount,replace,mul_sum] at h
  unfold failureMass
  rwa [sum_comm]

end Kagome.Projection
