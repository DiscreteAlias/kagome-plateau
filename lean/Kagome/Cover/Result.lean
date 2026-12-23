import Kagome.Cover.Margin
import Kagome.Color.Quotient

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

open Kagome.Projection Kagome.Span.Grid Kagome.Color.Bulk Kagome.Guide
variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable [Fintype T] (p : Paint u v) (w : Finset (Site T))

/-- All load assertions and all shell counts use the same fixed routing.
The successful-patch condition is exactly the indicator of (P). -/
def Realized {m n : ℕ} (C : T → Chart (grid m n) (torus u v)) (P : Plan C w) (l : ℕ) :=
  ∀ x, ∀ hx : events C w x = 0, ∃ Q : Flow (board C w P x hx) x l,
    (∀ d ∈ w, Within u v x l (up d) → ∑ f, Q.give d f = 6) ∧
    (∀ f, f ∈ missing p C w P l x ↔ received Q f < 1) ∧
    (∀ S : Finset (Face T), (((missing p C w P l x ∩ S).card : ℝ) / 4) ≤
      ∑ f ∈ S, (1 - received Q f))

theorem physical_rectangle {m n : ℕ} (fit : Fits u v m n) {l i j : ℕ}
    (hi : l+4 ≤ i) (hj : l+4 ≤ j) (im : i+(l+4) < m) (jn : j+(l+4) < n)
    (P : Plan (translates fit (-(offset u v i j))) w) :
    let C := translates fit (-(offset u v i j))
    Realized p w C P l ∧
      ∀ x, events C w x = 0 → ∀ r t b : ℕ, r+t ≤ b →
        (failures p w t ∩ ball u v x r).card ≤
          (1+3*t*(t+1)) * (crop u v x b (missing p C w P l x)).card := by
  dsimp only
  constructor
  · intro x hx
    have room := patch_margin fit w hi hj im jn P x hx
    obtain ⟨Q⟩ := flow_exists p (no_short fit 4 (by omega) (by omega)) room
    rw [missing_eq p _ _ _ _ _ hx]
    exact ⟨Q,fun _ => Flow.six p Q,hole_exact p Q room,shortfall p Q room⟩
  · intro x hx r t b le
    rw [missing_eq p _ _ _ _ _ hx]
    exact coverage_hex p _ _ _ _ _ le

theorem physical_square (fit : Fits u v (6*radius) (6*radius))
    (P : Plan (squares fit) w) :
    Realized p w (squares fit) P cutoff ∧
      Covered p w (events (squares fit) w) (missing p (squares fit) w P cutoff) :=
  ⟨(physical_rectangle p w fit (i := 3*radius) (j := 3*radius) (l := cutoff)
    (by decide) (by decide) (by decide) (by decide) P).1,square_coverage p w fit P⟩

/-- Expose the first active inequality on a literal finite quotient. -/
theorem torus_cover (Λ : AddSubgroup Lattice.Plane) [Fintype (Lattice.Plane ⧸ Λ)]
    [DecidableEq (Lattice.Plane ⧸ Λ)] (pres : Lattice.preserves Λ)
    (word : Finset (Site (Lattice.Plane ⧸ Λ)))
    (sys : SystoleAtLeast (Lattice.east Λ) (Lattice.north Λ) (100*radius)) :
    let paint₀ := Lattice.coloring Λ pres
    let C := squares (square_fits (by decide : 0 < radius) sys)
    ∃ P : Plan C word, Realized paint₀ word C P cutoff ∧
      ∀ i < shellCount, ∀ x, Active paint₀ word (events C word) x →
        window (ball (Lattice.east Λ) (Lattice.north Λ) 0 Bulk.inner) (F paint₀ word) x ≤
          9 * 2^40 * H paint₀ word (events C word) (missing paint₀ C word P cutoff) i x := by
  dsimp only
  exact ⟨selectPlan _ _,physical_square _ _ _ _⟩

end Kagome.Cover
