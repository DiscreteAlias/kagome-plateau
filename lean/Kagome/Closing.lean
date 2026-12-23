import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Bulk guide, p. 9. E is total energy relative to polarization, in units of J.
We cast the two counts separately. Subtracting first in ℕ would discard the
entire excess when computing q − k. The estimates here are inputs.
-/

set_option autoImplicit false

namespace Kagome.Guide

/-- The interface to the physical proof for one fixed sector and one state. -/
structure Estimates (Γ : ℝ) (q k : ℕ) (E : ℝ) where
  f : ℝ
  z : ℝ
  ι : ℝ
  hf : 0 ≤ f
  hz : 0 ≤ z
  hι : 0 ≤ ι
  hE : 0 ≤ E
  patch : ι ≤ Γ * E
  ambiguity : z ≤ (f + z) / 2^100 + 2^18 * E
  counting : f / 2^52 - 2^21 * z - 2^11 * ι ≤ 6 * ((q : ℝ) - k)

variable {Γ E : ℝ} {q k : ℕ}

/-- Keep the positive failure term. The form also applies at k = q. -/
theorem close (hΓ : 1 ≤ Γ) (a : Estimates Γ q k E) :
    6 * ((k : ℝ) - q) + a.f / 2^53 ≤ 2^41 * Γ * E := by
  have hscale : E ≤ Γ * E := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hΓ a.hE
  have hz : a.z ≤ a.f / 2^99 + 2^19 * E := by
    linarith only [a.ambiguity, a.hz]
  linarith only [a.counting, hz, a.patch, a.hf, a.hE, hscale]

/-- The retained six is independent of q. -/
theorem oneExtra (hΓ : 1 ≤ Γ) (a : Estimates Γ q (q+1) E) :
    6 + a.f / 2^53 ≤ 2^41 * Γ * E := by
  have h := close hΓ a
  rw [Nat.cast_add, Nat.cast_one] at h
  linarith only [h]

noncomputable def rate (Γ : ℝ) : ℝ := 6 / (2^41 * Γ)

theorem rate_pos (hΓ : 1 ≤ Γ) : 0 < rate Γ := by
  have : 0 < Γ := lt_of_lt_of_le zero_lt_one hΓ
  unfold rate
  positivity

/-- No convexity or induction in the number of excess flips is needed. -/
theorem sector (hΓ : 1 ≤ Γ) (a : Estimates Γ q k E) :
    rate Γ * ((k : ℝ) - q) ≤ E := by
  have hpos : 0 < Γ := lt_of_lt_of_le zero_lt_one hΓ
  unfold rate
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2^41 * Γ)]
  linarith only [close hΓ a, a.hf]

/-- There is one rate for the entire family. Γ is fixed before choosing x. -/
theorem uniform {X : Type*} (hΓ : 1 ≤ Γ)
    (q k : X → ℕ) (energy : X → ℝ)
    (inputs : ∀ x, Estimates Γ (q x) (k x) (energy x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ((k x : ℝ) - q x) ≤ energy x :=
  ⟨rate Γ, rate_pos hΓ, fun x => sector hΓ (inputs x)⟩

/-- A single excess flip cannot have energy below this common positive rate. -/
theorem oneExtra_floor (hΓ : 1 ≤ Γ) (a : Estimates Γ q (q+1) E) :
    rate Γ ≤ E := by
  have h := sector hΓ a
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one] at h
  exact h

/-- Scalar comparison against a crystal of zero relative cost at μ = 3 − h/J. -/
theorem field {μ : ℝ} (hΓ : 1 ≤ Γ) (a : Estimates Γ q k E)
    (hμ : 0 < μ) (hc : μ < rate Γ) (hne : k ≠ q) :
    0 < E - μ * ((k : ℝ) - q) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hdiff : (k : ℝ) - q < 0 := sub_neg.mpr (Nat.cast_lt.mpr h)
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg hμ hdiff).trans_le a.hE)
  · have hdiff : 0 < (k : ℝ) - q := sub_pos.mpr (Nat.cast_lt.mpr h)
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hc hdiff).trans_le (sector hΓ a))

end Kagome.Guide
