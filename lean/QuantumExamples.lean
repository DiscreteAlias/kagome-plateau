import Kagome

set_option autoImplicit false
set_option synthInstance.maxSize 1024

open Kagome Kagome.Plateau Kagome.Projection.Periodic Kagome.Color Kagome.Spin

/- Every sufficiently large rectangle with both side lengths divisible by three. -/
example (m n : ℕ) [NeZero m] [NeZero n] (dm : 3 ∣ m) (dn : 3 ∣ n)
    (hm : 100*2^100 ≤ m) (hn : 100*2^100 ≤ n)
    (ψ : State (Site (Rect m n))) (sector : Sector (packing (Rect m n) + 1) ψ)
    (unit : mass ψ = 1) (J : ℝ) (pos : 0 < J) :
    0 < J * width ∧ J * width ≤
      (bra ψ (uniformH (torus (right m n) (above m n)) J ψ -
        (pol (Face (Rect m n)) J : ℂ) • ψ)).re := by
  have h := box_colors dm dn
  let p : Paint (right m n) (above m n) := ⟨boxPaint dm dn,h.1,h.2⟩
  exact Quantum.extra_energy (generated_box m n) (paint_compatible p)
    (periods_box hm hn) ψ sector unit pos
