import Kagome.Counting

/-!
Bulk guide, p. 9. Average over a finite set of words with nonnegative
normalized weights. The choices on the classical side may vary with the word.
No independence, translation invariance or conditioning is assumed.
-/

set_option autoImplicit false

namespace Kagome.Guide

variable {W T : Type*} [Fintype W] [Fintype T] [AddCommGroup T]
variable {q k : ℕ} {Γ E : ℝ}

noncomputable def meanCount (p : W → ℝ) (A : W → T → ℝ) : ℝ :=
  ∑ w, p w * ∑ x, A w x

omit [AddCommGroup T] in
theorem mean_nonneg {p : W → ℝ} {A : W → T → ℝ} (hp : ∀ w, 0 ≤ p w)
    (hA : ∀ w x, 0 ≤ A w x) : 0 ≤ meanCount p A :=
  Finset.sum_nonneg (fun w _ =>
    mul_nonneg (hp w) (Finset.sum_nonneg (fun x _ => hA w x)))

theorem averageCounting (a : W → PatchData T q k)
    (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1) :
    meanCount p (fun w => (a w).F) / 2^52 - 2^21 * meanCount p (fun w => (a w).Z)
      - 2^11 * meanCount p (fun w => (a w).I) ≤ 6 * ((q : ℝ) - k) := by
  have perWord (w : W) :
      (2^52 : ℝ)⁻¹ * (p w * ∑ x, (a w).F x)
        - 2^21 * (p w * ∑ x, (a w).Z x)
        - 2^11 * (p w * ∑ x, (a w).I x) ≤ p w * (6 * ((q : ℝ) - k)) := by
    have h := mul_le_mul_of_nonneg_left (wordCounting (a w)) (hp w)
    linarith only [h]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun w _ => perWord w)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at s
  rw [← Finset.sum_mul, h1, one_mul] at s
  unfold meanCount
  rw [div_eq_inv_mul]
  exact s

/-- Insert exactly the two outstanding expectation estimates, (P) and (Q). -/
noncomputable def fromWords (a : W → PatchData T q k)
    (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1) (hE : 0 ≤ E)
    (patch : meanCount p (fun w => (a w).I) ≤ Γ * E)
    (ambiguity : meanCount p (fun w => (a w).Z) ≤
      (meanCount p (fun w => (a w).F) + meanCount p (fun w => (a w).Z)) / 2^100
        + 2^18 * E) : Estimates Γ q k E where
  f := meanCount p (fun w => (a w).F)
  z := meanCount p (fun w => (a w).Z)
  ι := meanCount p (fun w => (a w).I)
  hf := mean_nonneg hp (fun w => (a w).hF)
  hz := mean_nonneg hp (fun w => (a w).hZ)
  hι := mean_nonneg hp (fun w => (a w).hI)
  hE := hE
  patch := patch
  ambiguity := ambiguity
  counting := averageCounting a p hp h1

/-- Connected one-flip theorem, starting before the classical summation. -/
theorem oneExtraFromWords (a : W → PatchData T q (q+1))
    (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1) (hE : 0 ≤ E)
    (hΓ : 1 ≤ Γ)
    (patch : meanCount p (fun w => (a w).I) ≤ Γ * E)
    (ambiguity : meanCount p (fun w => (a w).Z) ≤
      (meanCount p (fun w => (a w).F) + meanCount p (fun w => (a w).Z)) / 2^100
        + 2^18 * E) :
    6 + meanCount p (fun w => (a w).F) / 2^53 ≤ 2^41 * Γ * E :=
  oneExtra hΓ (fromWords a p hp h1 hE patch ambiguity)

end Kagome.Guide
