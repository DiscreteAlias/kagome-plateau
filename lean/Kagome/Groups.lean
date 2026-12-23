import Kagome.Tail

/-!
Bulk guide, pp. 5–6. Collect the fixed-exterior groups of triangle
choices. We count all occurrences with multiplicity, including overlaps
between different events. The geometric cover, tail multiplicities and
energy congestion are outstanding hypotheses.
-/

set_option autoImplicit false

namespace Kagome.Triangle

open Complex

variable {W G : Type*} [Fintype W] [DecidableEq W] [Fintype G]

/-- Each group has its own number of free triangles and its own scale. -/
structure Groups (W G : Type*) where
  size : G → ℕ
  level : G → ℕ
  large : ∀ g, 2^(20 + level g) ≤ 48 * size g
  embed : ∀ g, Word (size g) → W

noncomputable def hit (u w : W) : ℝ := if w = u then 1 else 0

noncomputable def Groups.hits (b : Groups W G) (w : W) : ℝ :=
  ∑ g, hit (b.embed g (fun _ => 0)) w

noncomputable def Groups.leak (b : Groups W G) (w : W) : ℝ :=
  ∑ g, tail (b.level g) * ∑ u, hit (b.embed g u) w

noncomputable def Groups.spent (b : Groups W G) (ψ : W → ℂ) : ℝ :=
  ∑ g, 6 / (b.size g : ℝ) * ∑ i, ∑ u, charge (ψ ∘ b.embed g) i u

omit [Fintype G] in
theorem hitSum (p : W → ℝ) (u : W) : ∑ w, p w * hit u w = p u := by
  simp [hit, mul_ite]

theorem hitsSum (b : Groups W G) (p : W → ℝ) :
    ∑ w, p w * b.hits w = ∑ g, p (b.embed g (fun _ => 0)) := by
  simp only [Groups.hits, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hitSum]

theorem leakSum (b : Groups W G) (p : W → ℝ) :
    ∑ w, p w * b.leak w = ∑ g, tail (b.level g) * ∑ u, p (b.embed g u) := by
  simp only [Groups.leak, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [mul_left_comm (p _) (tail _)]
  rw [← Finset.mul_sum, hitSum]

/-- (Q) given three precise obligations. In particular the charge budget is
an assumption about the sum of weighted triangle energies. -/
theorem ambiguity (b : Groups W G) (ψ : W → ℂ) (F Z : W → ℝ) (E : ℝ)
    (cover : ∀ w, Z w ≤ b.hits w)
    (leakage : ∀ w, b.leak w ≤ (F w + Z w) / 2^100)
    (budget : b.spent ψ ≤ 2^18 * E) :
    (∑ w, normSq (ψ w) * Z w) ≤
      ((∑ w, normSq (ψ w) * F w) + (∑ w, normSq (ψ w) * Z w)) / 2^100 + 2^18 * E := by
  let p := fun w => normSq (ψ w)
  have hcov := Finset.sum_le_sum (s := Finset.univ)
    (fun w _ => mul_le_mul_of_nonneg_left (cover w) (normSq_nonneg (ψ w)))
  have hleak (w : W) : p w * b.leak w ≤
      (2^100 : ℝ)⁻¹ * (p w * F w + p w * Z w) := by
    have h := mul_le_mul_of_nonneg_left (leakage w)
      (show 0 ≤ p w from normSq_nonneg _)
    linarith only [h]
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hleak w)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hl
  have hs : (∑ w, p w * b.hits w) ≤ b.spent ψ + ∑ w, p w * b.leak w := by
    rw [hitsSum, leakSum, Groups.spent, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun g _ => groupBound (ψ ∘ b.embed g) (b.large g))
  apply hcov.trans
  apply hs.trans
  rw [add_comm, div_eq_inv_mul]
  exact add_le_add hl budget

end Kagome.Triangle
