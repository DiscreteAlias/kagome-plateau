import Kagome.Quantum.Mass
import Kagome.Cover.Counting

/-! Sum over centers without assuming any symmetry of the state. Bound
large failures by neighborhoods of the original failures and switches. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Color.Bulk
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} (p : Paint u v) (ψ : State (Site T))

noncomputable def both : ℝ :=
  meanCount (fun w => Complex.normSq (ψ w)) (F p) +
    meanCount (fun w => Complex.normSq (ψ w)) (Z p)

theorem both_nonneg : 0 ≤ both p ψ :=
  add_nonneg (mean_nonneg (fun _ => Complex.normSq_nonneg _) (fun _ _ => (F_bounds _ _ _).1))
    (mean_nonneg (fun _ => Complex.normSq_nonneg _) (Z_pos p))

omit [AddCommGroup T] in
theorem incidence (S : T → Finset (Finset (Site T))) :
    (∑ y, prob ψ (S y)) =
      ∑ w, Complex.normSq (ψ w) * ∑ y, flag (S y) w := by
  simp only [prob,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ)]
  apply sum_congr rfl
  intro y _
  simp [flag]

theorem failed_sum (r : ℕ) :
    (∑ y, failedMass p ψ y r) =
      ∑ w, Complex.normSq (ψ w) * ((failures p w r).card : ℝ) := by
  unfold failedMass
  rw [incidence]
  apply sum_congr rfl
  intro w _
  congr 1
  classical
  simp [flag,failures,marked]

theorem local_count (w : Finset (Site T)) (r : ℕ) :
    ((failures p w r).card : ℝ) ≤
      (2*(r:ℝ)+1)^2 * ((∑ y, F p w y) + ∑ y, Z p w y) := by
  have h := (deterministic_cover p w tau r).trans
    (Nat.mul_le_mul_right _ (ball_upper u v 0 r))
  rw [defect_count] at h
  rw [Z_count,show (∑ y, F p w y) = ((failures p w tau).card : ℝ) by simp [F,flag]]
  have h' : (failures p w r).card ≤ (2*r+1)^2 * ((failures p w tau).card +
      ((switches p w tau).card + (ambiguities p w tau radius).card)) :=
    h.trans (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast h'

theorem total_failure (r : ℕ) :
    (∑ y, failedMass p ψ y r) ≤ (2*(r:ℝ)+1)^2 * both p ψ := by
  rw [failed_sum,both]
  unfold meanCount
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro w _
  rw [← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (local_count p w r) (Complex.normSq_nonneg _)

omit [DecidableEq T] in
theorem centers (u v : T) (r : ℕ) (f : T → ℝ) :
    (∑ y, ∑ z ∈ ball u v y r, f z) = vol u v r * ∑ z, f z := by
  simp_rw [← window_eq]
  exact translateSum _ _

noncomputable def pairMass (j r : ℕ) (a b : Hue) :=
  ∑ y, prob ψ (targets p y (scale j) r a b)

open Kagome.Triangle

noncomputable def loss (j r : ℕ) : ℝ := tail j * (2*(r:ℝ)+1)^2

theorem pair_estimate (j r : ℕ) (a b : Hue) (C : T → Finset (Site T) → ℝ)
    (pos : ∀ z s, 0 ≤ C z s)
    (paid : ∀ (y : T) (g : Root p y (scale j) r a b) (i : Fin (nfree g)) (c : Word (nfree g)),
      Triangle.weight c ≤ C (anchor g i) (rest g c i)) :
    pairMass p ψ j r a b ≤
      576 * (∑ z, ∑ s, C z s * row ψ z s) + loss j r * both p ψ := by
  have h := sum_le_sum (s:=univ) fun y _ => center_estimate ψ rfl C pos (paid y)
  rw [sum_add_distrib,← mul_sum,← mul_sum,centers,← mul_assoc] at h
  apply h.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right (center_factor _ _ _)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (pos _ _) (row_pos _ _ _)
  · rw [loss,mul_assoc]
    exact mul_le_mul_of_nonneg_left (total_failure p ψ r) (by unfold tail; positivity)

end Kagome.Quantum
