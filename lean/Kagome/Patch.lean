import Kagome.Expectation
import Mathlib.Data.Complex.Basic

/-!
Bulk guide, p. 2. The residual estimate supplying a local spectral gap
is an input. The projection's only other required property is that its
amplitudes vanish on forbidden words.
-/

set_option autoImplicit false

namespace Kagome.Guide

open Complex

variable {W T A : Type*} [Fintype W] [Fintype T] [Fintype A]

/-- One patch projection per center, on the full word space. A indexes
faces. Occurrences may even be nonnegative real weights. -/
structure SpectralData (W T A : Type*) [Fintype W] [Fintype T] [Fintype A]
    (ψ : W → ℂ) (I : W → T → ℝ) (Γ E : ℝ) where
  g : ℝ
  L : ℝ
  projection : T → W → ℂ
  occurrences : T → A → ℝ
  faceEnergy : A → ℝ
  gap_pos : 0 < g
  ratio : L ≤ Γ * g
  energy : ∑ a, faceEnergy a = E
  positive : ∀ a, 0 ≤ faceEnergy a
  nonnegative : ∀ x a, 0 ≤ occurrences x a
  overlap : ∀ a, ∑ x, occurrences x a ≤ L
  bounded : ∀ w x, I w x ≤ 1
  vanishes : ∀ w x, I w x ≠ 0 → projection x w = 0
  residual : ∀ x, g * (∑ w, normSq (ψ w - projection x w)) ≤
    ∑ a, occurrences x a * faceEnergy a

variable {ψ : W → ℂ} {I : W → T → ℝ} {Γ E : ℝ}

theorem energy_nonneg (b : SpectralData W T A ψ I Γ E) : 0 ≤ E :=
  b.energy ▸ Finset.sum_nonneg (fun a _ => b.positive a)

/-- From a common patch gap and bounded overlap to (P). -/
theorem patch (b : SpectralData W T A ψ I Γ E) :
    meanCount (fun w => normSq (ψ w)) I ≤ Γ * E := by
  have h (x : T) (w : W) :
      normSq (ψ w) * I w x ≤ normSq (ψ w - b.projection x w) := by
    by_cases hi : I w x = 0
    · rw [hi, mul_zero]
      exact normSq_nonneg _
    · rw [b.vanishes w x hi, sub_zero]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (b.bounded w x) (normSq_nonneg (ψ w))
  have perPatch (x : T) : b.g * (∑ w, normSq (ψ w) * I w x) ≤
      ∑ a, b.occurrences x a * b.faceEnergy a :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => h x w)) b.gap_pos.le).trans
      (b.residual x)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => perPatch x)
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (f := fun x a =>
    b.occurrences x a * b.faceEnergy a)] at total
  have hs (a : A) : ∑ x, b.occurrences x a * b.faceEnergy a ≤ b.L * b.faceEnergy a := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (b.overlap a) (b.positive a)
  have hL := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hs a)
  rw [← Finset.mul_sum, b.energy] at hL
  apply le_of_mul_le_mul_left _ b.gap_pos
  have expanded : meanCount (fun w => normSq (ψ w)) I = ∑ w, ∑ x, normSq (ψ w) * I w x := by
    unfold meanCount
    apply Finset.sum_congr rfl
    intro w _
    exact Finset.mul_sum _ (I w) _
  rw [expanded]
  apply (total.trans hL).trans
  rw [← mul_assoc, mul_comm b.g Γ]
  exact mul_le_mul_of_nonneg_right b.ratio (energy_nonneg b)

end Kagome.Guide
