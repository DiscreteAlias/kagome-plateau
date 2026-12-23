import Kagome.Projection.Event

/-! Construct every field of Guide.SpectralData for physical spin states.
Multiplicity is a count of selected faces, not a quantum input. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Kagome.Span.Grid Finset

variable {U W A T : Type} [DecidableEq W] [Fintype W] [Fintype A] [DecidableEq A]
  [Fintype T] {H : Patch U W A} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
  (family : T → Chart (grid m n) H)

noncomputable def events (w : Finset W) (x : T) : ℝ := failure (family x).site w

def Overlap (B : ℝ) : Prop := ∀ a, ∑ x, occurs (family x) a ≤ B

noncomputable def factor (m n : ℕ) (B : ℝ) : ℝ := max 1 (B / gap (grid m n))

theorem factor_ge (m n : ℕ) (B : ℝ) : 1 ≤ factor m n B := le_max_left _ _

include hm hn in
theorem factor_bound (B : ℝ) : B ≤ factor m n B * gap (grid m n) :=
  (div_le_iff₀ (gap_pos hm hn)).mp (le_max_right _ _)

/-- The projection in the conditional bulk interface is now an actual
orthogonal projection on the host basis. -/
noncomputable def spectral {B : ℝ} (bound : Overlap family B) (ψ : State W) :
    Guide.SpectralData (Finset W) T A ψ (events family) (factor m n B) (weight H ψ) where
  g := gap (grid m n)
  L := B
  projection x := projection (family x).site (grid m n) ψ
  occurrences x := occurs (family x)
  faceEnergy := hostFace H ψ
  gap_pos := gap_pos hm hn
  ratio := factor_bound hm hn B
  energy := rfl
  positive _ := face_nonneg _ _ _ _
  nonnegative x := occurs_nonneg (family x)
  overlap := bound
  bounded w x := (failure_bounds (family x).site w).2
  vanishes w x := projection_vanishes hm hn (family x).site ψ w
  residual x := (embedded_residual (family x).site _ ψ).trans_eq (chart_cost (family x) ψ)

include hm hn in
theorem family_bound {B : ℝ} (bound : Overlap family B) (ψ : State W) :
    Guide.meanCount (fun w => Complex.normSq (ψ w)) (events family) ≤
      factor m n B * weight H ψ :=
  Guide.patch (spectral hm hn family bound ψ)

omit [Fintype A] [DecidableEq A] in
theorem sum_failure (ψ : State W) :
    ∑ x, failureMass (family x).site ψ =
      Guide.meanCount (fun w => Complex.normSq (ψ w)) (events family) := by
  unfold failureMass Guide.meanCount events
  rw [sum_comm]
  simp_rw [mul_sum]

include hm hn in
theorem physical_family {B : ℝ} (bound : Overlap family B)
    {J : ℝ} (hJ : 0 < J) (ψ : State W) :
    ∑ x, failureMass (family x).site ψ ≤ factor m n B * (energy H J ψ / J) := by
  rw [sum_failure,energy_formula,mul_div_cancel_left₀ _ hJ.ne']
  exact family_bound hm hn family bound ψ

omit [Fintype W] [Fintype A] in
theorem overlap_of_injective (h : ∀ f, Function.Injective (fun x => (family x).face f)) :
    Overlap family (Fintype.card (Triangle m n)) := by
  intro a
  unfold occurs
  rw [sum_comm]
  have b (f : Triangle m n) : (∑ x, if (family x).face f = a then (1 : ℝ) else 0) ≤ 1 := by
    by_cases ex : ∃ y, (family y).face f = a
    · obtain ⟨y,rfl⟩ := ex
      rw [sum_eq_single_of_mem y (mem_univ _),if_pos rfl]
      exact fun x _ ne => if_neg (fun e => ne (h f e))
    · simp [not_exists.mp ex]
  simpa using sum_le_sum (s := univ) (fun f _ => b f)

include hm hn in
theorem guide_bound (h : ∀ f, Function.Injective (fun x => (family x).face f)) (ψ : State W) :
    Guide.meanCount (fun w => Complex.normSq (ψ w)) (events family) ≤
      factor m n (Fintype.card (Triangle m n)) * weight H ψ :=
  family_bound hm hn family (overlap_of_injective family h) ψ

end Kagome.Projection
