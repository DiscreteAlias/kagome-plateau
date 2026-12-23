import Kagome.Cover.Compare

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

open Kagome.Projection Kagome.Spin Kagome.Span.Grid Kagome.Color.Bulk Kagome.Guide
variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable [Fintype T] (p : Paint u v) (sys : SystoleAtLeast u v (100*radius))

noncomputable def I := events (squares (square_fits (by decide : 0 < radius) sys))

theorem word_D (w : Finset (Site T)) :
    (∑ x, F p w x) / 2^52 - 2^21 * (∑ x, Z p w x) - 2^11 * (∑ x, I sys w x) ≤
      6 * ((packing T : ℝ) - w.card) :=
  wordCounting (data p w (I sys w) _ sys (event_binary _ _)
    (physical_active p _ w (selectPlan _ w)))

variable (ψ : State (Site T)) {k : ℕ}

/-- The guide's physical counting inequality, in the original word space. -/
theorem physical_D (hk : Sector k ψ) (unit : mass ψ = 1) :
    meanCount (fun w => Complex.normSq (ψ w)) (F p) / 2^52 -
      2^21 * meanCount (fun w => Complex.normSq (ψ w)) (Z p) -
      2^11 * meanCount (fun w => Complex.normSq (ψ w)) (I sys) ≤
        6 * ((packing T : ℝ) - k) :=
  Bulk.average p ψ hk unit sys (I sys) (event_binary _)
    (fun w _ => ⟨_,physical_active p _ w (selectPlan _ w)⟩)

theorem one_flip_D (hk : Sector (packing T + 1) ψ) (unit : mass ψ = 1) :
    6 + meanCount (fun w => Complex.normSq (ψ w)) (F p) / 2^52 ≤
      2^21 * meanCount (fun w => Complex.normSq (ψ w)) (Z p) +
      2^11 * meanCount (fun w => Complex.normSq (ψ w)) (I sys) := by
  have h := physical_D p sys ψ hk unit
  rw [Nat.cast_add,Nat.cast_one] at h
  linarith only [h]

noncomputable def gamma : ℝ :=
  factor (6*radius) (6*radius) (Fintype.card (Triangle (6*radius) (6*radius)))

theorem gamma_ge : 1 ≤ gamma := factor_ge _ _ _

/-- This is the remaining quantum input. It is a hypothesis only in
the final reduction below. -/
def Qbound : Prop :=
  meanCount (fun w => Complex.normSq (ψ w)) (Z p) ≤
    (meanCount (fun w => Complex.normSq (ψ w)) (F p) +
      meanCount (fun w => Complex.normSq (ψ w)) (Z p)) / 2^100 +
        2^18 * weight (torus u v) ψ

noncomputable def estimates (sys : SystoleAtLeast u v (100*radius))
    (hk : Sector k ψ) (unit : mass ψ = 1) (q : Qbound p ψ) :
    Estimates gamma (packing T) k (weight (torus u v) ψ) where
  f := meanCount (fun w => Complex.normSq (ψ w)) (F p)
  z := meanCount (fun w => Complex.normSq (ψ w)) (Z p)
  ι := meanCount (fun w => Complex.normSq (ψ w)) (I sys)
  hf := mean_nonneg (fun _ => Complex.normSq_nonneg _) (fun _ _ => (F_bounds _ _ _).1)
  hz := mean_nonneg (fun _ => Complex.normSq_nonneg _) (Z_pos p)
  hι := mean_nonneg (fun _ => Complex.normSq_nonneg _) (fun w x => by
    rcases event_binary (squares (square_fits (by decide : 0 < radius) sys)) w x with h|h <;>
      simp [I,h])
  hE := weight_nonneg _ _
  patch := centered_P (by decide : 0 < radius) sys ψ
  ambiguity := q
  counting := physical_D p sys ψ hk unit

include sys in
theorem energy_if_Q (hk : Sector k ψ) (unit : mass ψ = 1) (q : Qbound p ψ) :
    0 < rate gamma ∧ rate gamma * ((k : ℝ) - packing T) ≤ weight (torus u v) ψ :=
  ⟨rate_pos gamma_ge,sector gamma_ge (estimates p ψ sys hk unit q)⟩

include sys in
theorem one_flip_if_Q (hk : Sector (packing T + 1) ψ) (unit : mass ψ = 1) (q : Qbound p ψ) :
    6 + meanCount (fun w => Complex.normSq (ψ w)) (F p) / 2^53 ≤
      2^41 * gamma * weight (torus u v) ψ :=
  oneExtra gamma_ge (estimates p ψ sys hk unit q)

end Kagome.Cover
