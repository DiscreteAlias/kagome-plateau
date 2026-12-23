import Kagome.Triangle

/-!
Bulk guide, p. 5. The dyadic tail and the weighted estimate for one fixed
group. The input 2^(20+j) ≤ 48 n is the geometric supply of occupied faces.
-/

set_option autoImplicit false

namespace Kagome.Triangle

open Complex

/-- t⁻⁶⁴ for t = 2^(20+j). -/
noncomputable def tail (j : ℕ) : ℝ := (((2 : ℝ)^(20+j))^64)⁻¹

theorem dyadic (j : ℕ) : 336 * (3 + (20+j)*64) ≤ 2^(20+j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ]
    omega

theorem smallTail {n d j : ℕ} (ht : 2^(20+j) ≤ 48*n) (hbad : n < 7*d) :
    6 * ((2 : ℝ)^d)⁻¹ ≤ tail j := by
  have h := dyadic j
  have he : 3 + (20+j)*64 ≤ d := by omega
  unfold tail
  rw [← pow_mul, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (2 : ℝ)^3 * 2^((20+j)*64) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (2 : ℝ)^d := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) he

variable {n j : ℕ}

theorem changes_le (w : Word n) : changes w ≤ n := by
  have h (i : Fin n) : bit (w i) ≤ 1 := by
    unfold bit
    split <;> decide
  simpa [changes] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem coefficient (w : Word n) (ht : 2^(20+j) ≤ 48*n) :
    -((n : ℝ) * tail j) ≤ ((n : ℝ) - 7 * changes w) * weight w := by
  have hw : 0 ≤ weight w := by unfold weight; positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  by_cases bad : n < 7 * changes w
  · have hd : (changes w : ℝ) ≤ n := Nat.cast_le.mpr (changes_le w)
    have hl : 6 * weight w ≤ tail j := smallTail ht bad
    linarith only [mul_le_mul_of_nonneg_left hl hn, mul_le_mul_of_nonneg_right hd hw]
  · have hd : (7 : ℝ) * changes w ≤ n := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_not_lt bad)
    exact le_trans (neg_nonpos.mpr (mul_nonneg hn (by unfold tail; positivity)))
      (mul_nonneg (sub_nonneg.mpr hd) hw)

/-- The single-group part of (W), for all 3^n amplitudes at once.
The remainder is proportional to the mass of this group. -/
theorem groupBound (ψ : Word n → ℂ) (ht : 2^(20+j) ≤ 48*n) :
    normSq (ψ (fun _ => 0)) ≤
      6 / (n : ℝ) * (∑ i, ∑ w, charge ψ i w) + tail j * ∑ w, normSq (ψ w) := by
  have htpos : 0 < 2^(20+j) := Nat.pow_pos (by decide)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let base : Word n := fun _ => 0
  have h (w : Word n) :
      (if w = base then (n : ℝ) * normSq (ψ w) else 0) ≤
        ((n : ℝ) - 7 * changes w) * mass ψ w + (n : ℝ) * tail j * normSq (ψ w) := by
    by_cases hb : w = base
    · subst w
      have h0 : changes base = 0 := by simp [changes, base, bit]
      have hpos := mul_nonneg (mul_nonneg hn.le
        (show 0 ≤ tail j by unfold tail; positivity)) (normSq_nonneg (ψ base))
      simpa only [if_true, mass, weight, h0, Nat.cast_zero, mul_zero, sub_zero,
        pow_zero, inv_one, one_mul] using le_add_of_nonneg_right
          (a := (n : ℝ) * normSq (ψ base)) hpos
    · rw [if_neg hb, mass]
      linarith only [mul_le_mul_of_nonneg_right (coefficient w ht) (normSq_nonneg (ψ w))]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun w _ => h w)
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.sum_add_distrib,
      ← Finset.mul_sum] at s
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hn.ne', ← mul_assoc]
  exact s.trans (add_le_add_right (weighted ψ) _)

end Kagome.Triangle
