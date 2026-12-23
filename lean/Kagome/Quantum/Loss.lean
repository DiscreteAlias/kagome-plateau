import Kagome.Quantum.Incidence

/-! Exact real inequalities for the regular scales and the additional large
failure radius. These bounds hold for every finite cutoff. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Triangle Kagome.Color.Bulk

theorem ordinary_loss (j : ℕ) :
    loss j (2*scale j) ≤ (1 / 2^110) * ((2:ℝ)^j)⁻¹ := by
  let t : ℝ := 2^(20+j)
  have pos : 0 < t := by unfold t; positivity
  have one : 1 ≤ t := one_le_pow₀ (by norm_num)
  have poly : (2*(2*t)+1)^2 ≤ 25*t^2 := by
    calc
      _ ≤ (5*t)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [one]) _
      _ = _ := by ring
  have room : 25 * (2:ℝ)^110 * 2^j ≤ t^62 := by
    calc
      _ ≤ (2:ℝ)^5 * 2^110 * 2^j := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2:ℝ)^(5+110+j) := by rw [pow_add,pow_add]
      _ ≤ _ := by
        unfold t
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold loss tail scale
  push_cast
  change (t^64)⁻¹ * (2*(2*t)+1)^2 ≤ _
  rw [one_div,← mul_inv,inv_mul_le_iff₀ (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ 25*t^2 * (2^110*2^j) := mul_le_mul_of_nonneg_right poly (by positivity)
    _ = t^2 * (25 * 2^110 * 2^j) := by ring
    _ ≤ t^2 * t^62 := mul_le_mul_of_nonneg_left room (by positivity)
    _ = _ := by rw [← pow_add]

theorem extra_loss : loss 0 (3*radius) ≤ 1 / 2^110 := by
  norm_num [loss,tail,radius,tau]

theorem geometric (n : ℕ) :
    (∑ j ∈ range n, ((2:ℝ)^j)⁻¹) + 2*((2:ℝ)^n)⁻¹ = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ,mul_inv_rev]
    linarith only [ih]

theorem all_loss (n : ℕ) :
    loss 0 (3*radius) + (∑ j ∈ range n, loss j (2*scale j)) ≤ 3 / 2^110 := by
  have h := sum_le_sum (s:=range n) (fun j _ => ordinary_loss j)
  rw [← mul_sum] at h
  have rem : 0 ≤ ((2:ℝ)^n)⁻¹ := by positivity
  linarith only [h,extra_loss,geometric n,rem]

end Kagome.Quantum
