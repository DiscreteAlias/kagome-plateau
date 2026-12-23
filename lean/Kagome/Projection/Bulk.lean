import Kagome.Projection.Translate

/-! Inequality (P) in the bulk guide, including a size-independent choice
of constant and the centered square under the stated period condition.
The other two inputs to the bulk argument are separate questions. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Projection.Periodic
open Kagome.Spin Kagome.Disk Kagome.Span.Grid Finset

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
  (fit : Fits u v m n) (d : T)

noncomputable def translateData (ψ : State (Site T)) :
    Guide.SpectralData (Finset (Site T)) T (Face T) ψ (events (translates fit d))
      (factor m n ((m : ℝ) * n)) (weight (torus u v) ψ) :=
  spectral hm hn _ (translate_overlap fit d) ψ

include hm hn in
theorem translate_bound (ψ : State (Site T)) :
    gap (grid m n) * (∑ x, failureMass (sites fit (x+d)) ψ) ≤
      (m : ℝ) * n * weight (torus u v) ψ := by
  rw [mul_sum,← total_cost fit d]
  exact sum_le_sum fun x _ => failure_bound hm hn (translates fit d x).site ψ

include hm hn in
theorem guide_P (ψ : State (Site T)) :
    Guide.meanCount (fun w => Complex.normSq (ψ w)) (events (translates fit d)) ≤
      factor m n (Fintype.card (Triangle m n)) * weight (torus u v) ψ := by
  apply guide_bound hm hn
  intro f x y h
  change faces fit (x+d) f = faces fit (y+d) f at h
  rw [face_apply,face_apply] at h
  exact add_right_cancel (add_right_cancel (congrArg Prod.fst h))

omit [AddCommGroup T] [DecidableEq T] in
theorem polarized (J : ℝ) : pol (Face T) J = -3 * J * Fintype.card T := by
  simp only [pol,Face,Fintype.card_prod,Fintype.card_bool]
  push_cast
  ring

theorem relative_mean {ψ : State (Site T)} (unit : mass ψ = 1) (J : ℝ) :
    mean (uniformH (torus u v) J) ψ - pol (Face T) J = J * weight (torus u v) ψ := by
  rw [torus_field,mean_shift,unit,mul_one,add_sub_cancel_right,energy_formula]

include hm hn in
theorem physical_P (ψ : State (Site T)) (unit : mass ψ = 1) {J : ℝ} (hJ : 0 < J) :
    (∑ x, failureMass (sites fit (x+d)) ψ) ≤
      ((m : ℝ) * n / gap (grid m n)) *
        ((mean (uniformH (torus u v) J) ψ - pol (Face T) J) / J) := by
  rw [relative_mean unit,mul_div_cancel_left₀ _ hJ.ne',div_mul_eq_mul_div,
    le_div_iff₀ (gap_pos hm hn),mul_comm]
  exact translate_bound hm hn fit d ψ

include hm hn in
/-- The constant is chosen before the group, its generators, the placement
offset, the exchange strength and the state. -/
theorem uniform_rectangle :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (a b : G) (ok : Fits a b m n) (off : G) (J : ℝ), 0 < J →
      ∀ ψ : State (Site G), mass ψ = 1 →
        (∑ x, failureMass (sites ok (x+off)) ψ) ≤
          C * ((mean (uniformH (torus a b) J) ψ - pol (Face G) J) / J) := by
  refine ⟨(m : ℝ) * n / gap (grid m n),
    div_pos (mul_pos (by exact_mod_cast hm) (by exact_mod_cast hn)) (gap_pos hm hn),?_⟩
  intro G _ _ _ a b ok off J hJ ψ unit
  exact physical_P hm hn ok off ψ unit hJ

variable {R : ℕ}

omit [Fintype T] [DecidableEq T] in
theorem square_fits (hr : 0 < R) (hs : SystoleAtLeast u v (100*R)) :
    Fits u v (6*R) (6*R) := fits_of_systole hs (by omega)

/-- The guide uses the square x + [-3R,3R]². Reindexing starts at the
lower-left corner, with all four rows of rim edges included. -/
theorem centered_P (hr : 0 < R) (hs : SystoleAtLeast u v (100*R))
    (ψ : State (Site T)) :
    Guide.meanCount (fun w => Complex.normSq (ψ w))
      (events (translates (square_fits hr hs) (-(offset u v (3*R) (3*R))))) ≤
      factor (6*R) (6*R) (Fintype.card (Triangle (6*R) (6*R))) * weight (torus u v) ψ :=
  guide_P (by omega) (by omega) _ _ ψ

end Kagome.Projection.Periodic
