import Kagome.Cover.Count
import Kagome.Cover.Embed

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

open Kagome.Spin Kagome.Projection Kagome.Span.Grid Kagome.Color.Bulk
variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable [Fintype T] {m n : ℕ} (p : Paint u v)
  (C : T → Chart (grid m n) (torus u v)) (w : Finset (Site T))

/-- One measured-word witness per successful center, chosen before
specifying any moving radius. -/
structure Plan where
  route : ∀ x, events C w x = 0 → Chains (C x) w
  valid : ∀ x hx, Routing (grid m n) (listed (inside (C x).site w)) (route x hx)

noncomputable def selectPlan : Plan C w where
  route _ h := Classical.choose ((failure_zero _ _).mp h)
  valid _ h := Classical.choose_spec ((failure_zero _ _).mp h)

variable (P : Plan C w) (l : ℕ)

def board (x : T) (hx : events C w x = 0) : Tracks u v w :=
  tracks (C x) w (P.route x hx) (P.valid x hx)

noncomputable def missing (x : T) : Finset (Face T) := by
  classical
  exact if hx : events C w x = 0 then holes (tiles p (board C w P x hx) x l) else ∅

theorem missing_eq (x : T) (hx : events C w x = 0) :
    missing p C w P l x = holes (tiles p (board C w P x hx) x l) := by
  rw [missing,dif_pos hx]

theorem plan_cover : Covered p w (events C w) (missing p C w P l) :=
  covered_of_tiles p _ _ (fun x hx => ⟨_,missing_eq p C w P l x hx⟩)

omit [Fintype T] in
theorem event_binary (x : T) : events C w x = 0 ∨ events C w x = 1 := by
  unfold events Kagome.Projection.failure
  split <;> simp

/-- The second local obligation kept separate for subsequent use. -/
def Compare (p : Paint u v) (w : Finset (Site T)) (I : T → ℝ) (S : T → Finset (Face T)) :=
  ∀ i < Kagome.Guide.shellCount, ∀ x, Active p w I x →
    H p w I S i x / 4 - 162 * 2^40 * (H p w I S (i+1) x - H p w I S i x)
      - 2^17 * Kagome.Guide.window (ball u v 0 outer) (Z p w) x ≤
        Kagome.Guide.window (ball u v 0 (middle i)) (D p w) x

theorem active_iff :
    ActiveBounds p w (events C w) (missing p C w P l) ↔
    Compare p w (events C w) (missing p C w P l) :=
  ⟨fun h => h.compare,fun h => ⟨plan_cover p C w P l,h⟩⟩

def cutoff : ℕ := radius + 10*tau

def squares (fit : Fits u v (6*radius) (6*radius)) :=
  translates fit (-(offset u v (3*radius) (3*radius)))

theorem square_coverage (fit : Fits u v (6*radius) (6*radius))
    (plan : Plan (squares fit) w) :
    Covered p w (events (squares fit) w) (missing p (squares fit) w plan cutoff) :=
  plan_cover p _ _ _ _

theorem guide_coverage (sys : SystoleAtLeast u v (100*radius)) :
    let C₀ := squares (square_fits (by decide : 0 < radius) sys)
    ∃ plan : Plan C₀ w, Covered p w (events C₀ w) (missing p C₀ w plan cutoff) :=
  ⟨selectPlan _ w,square_coverage _ _ _ _⟩

end Kagome.Cover
