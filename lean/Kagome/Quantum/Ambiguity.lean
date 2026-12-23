import Kagome.Quantum.Switches

/-! Average the pointwise cover on the full spin space. Both inequalities
hold without normalization, a fixed sector or an injectivity radius. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

section
variable {W U I : Type} [Fintype W] [Fintype U] (μ : W → ℝ)

theorem distribute (s : Finset I) (f : I → W → U → ℝ) :
    meanCount μ (fun w x => ∑ i ∈ s, f i w x) = ∑ i ∈ s, meanCount μ (f i) := by
  unfold meanCount
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro w _
  rw [← mul_sum,sum_comm]

theorem two_events (f g : W → U → ℝ) :
    meanCount μ (fun w x => f w x + g w x) = meanCount μ f + meanCount μ g := by
  unfold meanCount
  simp only [sum_add_distrib,mul_add]

end

open Kagome.Color.Bulk
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} (p : Paint u v) (ψ : State (Site T))

theorem average_hits (j r : ℕ) :
    meanCount (fun w => Complex.normSq (ψ w)) (pairHits p j r) =
      ∑ a, ∑ b, pairMass p ψ j r a b := by
  unfold pairHits
  rw [distribute]
  apply sum_congr rfl
  intro a _
  rw [distribute]
  exact sum_congr rfl fun b _ => (incidence ψ (fun y => targets p y (scale j) r a b)).symm

theorem average_cover {n : ℕ} (hn : ScaleCover p n) :
    meanCount (fun w => Complex.normSq (ψ w)) (Z p) ≤ ∑ a, ∑ b, allMass p ψ n a b := by
  let μ := fun w : Finset (Site T) => Complex.normSq (ψ w)
  calc
    _ ≤ meanCount μ (fun w y => pairHits p 0 (3*radius) w y +
        ∑ j ∈ range n, pairHits p j (2*scale j) w y) := by
      exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun y _ => hits_cover p hn w y) (Complex.normSq_nonneg _)
    _ = _ := by
      unfold μ
      rw [two_events,distribute,average_hits]
      simp_rw [average_hits]
      rw [sum_comm (s:=range n),← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      rw [sum_comm (s:=range n),← sum_add_distrib]
      rfl

/-- A stronger form of (Q) with explicit unused margin in both coefficients. -/
theorem sharp_Q (gen : Generated u v) :
    meanCount (fun w => Complex.normSq (ψ w)) (Z p) ≤
      46656 * weight (torus u v) ψ + 27 / 2^110 * both p ψ := by
  obtain ⟨n,hn⟩ := cutoff p gen
  exact (average_cover p ψ hn).trans (all_pairs p ψ n)

/-- Physical quantum ambiguity inequality on the unrestricted word space. -/
theorem physical_Q (gen : Generated u v) : Cover.Qbound p ψ := by
  change meanCount (fun w => Complex.normSq (ψ w)) (Z p) ≤
    both p ψ / 2^100 + 2^18 * weight (torus u v) ψ
  linarith only [sharp_Q p ψ gen,weight_nonneg (torus u v) ψ,both_nonneg p ψ]

end Kagome.Quantum
