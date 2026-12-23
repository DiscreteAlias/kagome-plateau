import Kagome.Radius
import Kagome.Closing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
Bulk guide, pp. 8–9. This is the passage from a local estimate for each
center and radius to (D) on a word and then to (D) in expectation. The
geometry and local routing estimate are explicit fields of PatchData.
-/

set_option autoImplicit false

namespace Kagome.Guide

variable {T : Type*} [AddCommGroup T] [Fintype T]

noncomputable def window (s : Finset T) (d : T → ℝ) (x : T) : ℝ :=
  ∑ u ∈ s, d (x + u)

/-- Works for signed data. The same offset set is used at every center. -/
theorem translateSum (s : Finset T) (d : T → ℝ) :
    ∑ x, window s d x = (s.card : ℝ) * ∑ x, d x := by
  unfold window
  rw [Finset.sum_comm]
  have translate (u : T) : ∑ x, d (x + u) = ∑ x, d x :=
    Equiv.sum_comp (Equiv.addRight u) d
  simp_rw [translate]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Data for a single word. The inner, outer and moving windows stand for
B(R/4), B(R+8) and B(aᵢ). H i x counts holes of the patch centered at x.
The bound at the final index uses at most two holes per outer site in
an active patch and an outer failure count at least one there. -/
structure PatchData (T : Type*) [AddCommGroup T] [Fintype T] (q k : ℕ) where
  F : T → ℝ
  Z : T → ℝ
  I : T → ℝ
  d : T → ℝ
  H : ℕ → T → ℝ
  inner : Finset T
  outer : Finset T
  ball : ℕ → Finset T
  hF : ∀ x, 0 ≤ F x
  hZ : ∀ x, 0 ≤ Z x
  hI : ∀ x, 0 ≤ I x
  hH : ∀ i x, 0 ≤ H i x
  balance : ∑ x, d x = 6 * ((q : ℝ) - k)
  inner_min : 9 * 2^40 ≤ (inner.card : ℝ)
  outer_max : (outer.card : ℝ) ≤ 2^203
  vpos : ∀ i < shellCount, 0 < ((ball i).card : ℝ)
  vinner : ∀ i < shellCount, ((ball i).card : ℝ) ≤ 16 * inner.card
  vouter : ∀ i < shellCount, (outer.card : ℝ) ≤ 16 * (ball i).card
  last : ∀ x, H shellCount x ≤ 2 * outer.card * window outer F x
  localBound : ∀ i < shellCount, ∀ x,
    (72 * 2^40 : ℝ)⁻¹ * window inner F x + (8 : ℝ)⁻¹ * H i x
      - 162 * 2^40 * (H (i+1) x - H i x)
      - 2^17 * window outer Z x - 2^11 * (ball i).card * I x ≤ window (ball i) d x

variable {q k : ℕ}

/-- Sum the final-index cap. It scales with failures, even if they are rare. -/
theorem holeCap (a : PatchData T q k) :
    (∑ x, a.H shellCount x) + (∑ x, a.F x) ≤ (2 : ℝ)^408 * ∑ x, a.F x := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => a.last x)
  rw [← Finset.mul_sum, translateSum] at h
  have hF : 0 ≤ ∑ x, a.F x := Finset.sum_nonneg (fun x _ => a.hF x)
  have hs := mul_self_le_mul_self (Nat.cast_nonneg _) a.outer_max
  have hsq := mul_le_mul_of_nonneg_right hs hF
  rw [show (408 : ℕ) = 2 + (203 + 203) by decide, pow_add, pow_add]
  linarith only [h, hsq, hF]

/-- The scalar payment for one slow shell. V is strictly positive, so
the proof works for either sign of D. -/
theorem payShell {F Z I D H H' V V₀ Vp : ℝ}
    (hF : 0 ≤ F) (hZ : 0 ≤ Z) (hH : 0 ≤ H) (hV : 0 < V)
    (hmin : 9 * 2^40 ≤ V₀) (hinner : V ≤ 16 * V₀) (houter : Vp ≤ 16 * V)
    (hslow : 2^52 * (H' - H) ≤ H + F)
    (hsum : (72 * 2^40 : ℝ)⁻¹ * (V₀ * F) + (8 : ℝ)⁻¹ * H
      - 162 * 2^40 * (H' - H) - 2^17 * (Vp * Z) - 2^11 * V * I ≤ V * D) :
    F / 2^52 - 2^21 * Z - 2^11 * I ≤ D := by
  apply le_of_mul_le_mul_left _ hV
  have hm := mul_le_mul_of_nonneg_right hmin hF
  have hi := mul_le_mul_of_nonneg_right hinner hF
  have ho := mul_le_mul_of_nonneg_right houter hZ
  linarith only [hF, hH, hm, hi, ho, hslow, hsum]

/-- (D), for one word. We sum over all centers at fixed i first. -/
theorem wordCounting (a : PatchData T q k) :
    (∑ x, a.F x) / 2^52 - 2^21 * (∑ x, a.Z x) - 2^11 * (∑ x, a.I x) ≤
      6 * ((q : ℝ) - k) := by
  have hF := Finset.sum_nonneg (s := Finset.univ) (fun x _ => a.hF x)
  have hZ := Finset.sum_nonneg (s := Finset.univ) (fun x _ => a.hZ x)
  have hH (j : ℕ) := Finset.sum_nonneg (s := Finset.univ) (fun x _ => a.hH j x)
  have allShells (i : ℕ) (hi : i < shellCount) :
      (72 * 2^40 : ℝ)⁻¹ * (a.inner.card * ∑ x, a.F x) + (8 : ℝ)⁻¹ * (∑ x, a.H i x)
        - 162 * 2^40 * ((∑ x, a.H (i+1) x) - ∑ x, a.H i x)
        - 2^17 * (a.outer.card * ∑ x, a.Z x)
        - 2^11 * (a.ball i).card * (∑ x, a.I x) ≤
          (a.ball i).card * (6 * ((q : ℝ) - k)) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => a.localBound i hi x)
    simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      translateSum, a.balance] using h
  obtain ⟨i, hi, slow⟩ := commonRadius (H := fun j => ∑ x, a.H j x) hF (hH 0) (holeCap a)
  exact payShell hF hZ (hH i) (a.vpos i hi) a.inner_min
    (a.vinner i hi) (a.vouter i hi) slow (allShells i hi)

end Kagome.Guide
