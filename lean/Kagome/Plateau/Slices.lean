import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Sqrt

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Orthogonal decomposition by the number of flipped spins.
The last sector is included by taking the range through the site count. -/
variable {E : Type} [Fintype E]

noncomputable def piece (ψ : Finset E → ℂ) (k : ℕ) : Finset E → ℂ :=
  fun w => if w.card = k then ψ w else 0

def levels (E : Type) [Fintype E] := range (Fintype.card E + 1)

theorem contains (w : Finset E) : w.card ∈ levels E :=
  mem_range.mpr (Nat.lt_succ_of_le (card_le_univ w))

omit [Fintype E] in
theorem support (ψ : Finset E → ℂ) (k : ℕ) (w : Finset E) (h : w.card ≠ k) :
    piece ψ k w = 0 := if_neg h

omit [Fintype E] in
theorem here (ψ : Finset E → ℂ) (w : Finset E) : piece ψ w.card w = ψ w := if_pos rfl

theorem sum_piece (ψ : Finset E → ℂ) : ∑ k ∈ levels E, piece ψ k = ψ := by
  ext w : 1
  rw [sum_apply]
  simp [piece,contains]

theorem by_level {R : Type} [AddCommMonoid R] (f : ℕ → Finset E → R)
    (vanish : ∀ k w, w.card ≠ k → f k w = 0) :
    (∑ k ∈ levels E, ∑ w, f k w) = ∑ w, f w.card w := by
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  exact sum_eq_single_of_mem w.card (contains w) (fun k _ h => vanish k w (Ne.symm h))

/-- A sum of nonnegative terms vanishes exactly when every term vanishes. -/
theorem all_zero {I : Type} (s : Finset I) (f : I → ℝ) (pos : ∀ i ∈ s, 0 ≤ f i)
    (h : ∑ i ∈ s, f i = 0) (i : I) (hi : i ∈ s) : f i = 0 :=
  le_antisymm ((single_le_sum pos hi).trans_eq h) (pos i hi)

theorem agree_piece (ψ : Finset E → ℂ) (q : ℕ)
    (h : ∀ k ∈ levels E, k ≠ q → piece ψ k = 0) :
    ∀ w : Finset E, w.card ≠ q → ψ w = 0 := by
  intro w ne
  rw [← here ψ w,h w.card (contains w) ne]
  rfl

end Kagome.Plateau
