import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Bulk guide, p. 8. H is already summed over the centers of ONE measurement
outcome. A common index is chosen only after this sum. Strict growth in the
contradiction argument also covers F = 0 without ever dividing by F.
-/

set_option autoImplicit false

namespace Kagome.Guide

/-- If every step were fast, B steps would more than double the starting
lower bound. Only the initial and final values need a bound. -/
theorem slowStep (H : ℕ → ℝ) (F : ℝ) (B m : ℕ)
    (hB : 0 < B) (hm : 0 < m) (hF : 0 ≤ F) (h0 : 0 ≤ H 0)
    (cap : H (B*m) + F ≤ (2 : ℝ)^m * F) :
    ∃ i < B*m, (B : ℝ) * (H (i+1) - H i) ≤ H i + F := by
  by_contra bad
  have hB' : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  let r : ℝ := 1 + (B : ℝ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have step (i : ℕ) (hi : i < B*m) : r * (H i + F) < H (i+1) + F := by
    have hs : H i + F < (B : ℝ) * (H (i+1) - H i) :=
      lt_of_not_ge (fun h => bad ⟨i, hi, h⟩)
    rw [mul_comm (B : ℝ)] at hs
    have hd := (div_lt_iff₀ hB').mpr hs
    unfold r
    rw [add_mul, one_mul, ← div_eq_inv_mul]
    linarith only [hd]
  have grow (i : ℕ) (hi : i < B*m) : r^(i+1) * F < H (i+1) + F := by
    induction i with
    | zero =>
      rw [pow_one]
      apply lt_of_le_of_lt _ (step 0 hi)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h0) hr
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hi)).le hr) (step _ hi)
  have doubling : (2 : ℝ) ≤ r^B := by
    have hh : -2 ≤ (B : ℝ)⁻¹ := le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)
    have h := one_add_mul_le_pow hh B
    rw [mul_inv_cancel₀ hB'.ne', one_add_one_eq_two] at h
    exact h
  have lower : (2 : ℝ)^m * F ≤ r^(B*m) * F := by
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) doubling m) hF
  have hn : 0 < B*m := Nat.mul_pos hB hm
  have last := grow (B*m - 1) (Nat.sub_lt hn Nat.zero_lt_one)
  rw [Nat.sub_add_cancel hn] at last
  exact (lower.trans_lt last).not_ge cap

/-- B = 4096 τ², τ = 2^20. R/(8τ) = 2^77 steps. -/
def shellCount : ℕ := 2^52 * 2^25

theorem commonRadius {H : ℕ → ℝ} {F : ℝ} (hF : 0 ≤ F) (h0 : 0 ≤ H 0)
    (cap : H shellCount + F ≤ (2 : ℝ)^408 * F) :
    ∃ i < shellCount, (2 : ℝ)^52 * (H (i+1) - H i) ≤ H i + F := by
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 408 ≤ 2^25 by decide)
  have h := slowStep H F (2^52) (2^25) (by decide) (by decide) hF h0
    (cap.trans (mul_le_mul_of_nonneg_right hpow hF))
  simpa only [shellCount, Nat.cast_pow, Nat.cast_ofNat] using h

end Kagome.Guide
