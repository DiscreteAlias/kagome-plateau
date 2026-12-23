import Kagome.Plateau.Boxes

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! A surface-to-volume estimate with arbitrary aspect ratio.
Both side lengths tend to infinity, with no divisibility restriction. -/
instance pad_ne (x : ℕ) : NeZero (pad x) := ⟨by have := larger x; omega⟩
abbrev Host (x y : ℕ) := Rect (pad x) (pad y)

def active (x y : ℕ) := sample (pad x) (pad y) x y

noncomputable def openBox (x y : ℕ) (J h : ℝ) :=
  openH (right (pad x) (pad y)) (above (pad x) (pad y)) (active x y) J h

theorem active_count (x y : ℕ) : (active x y).card = 3*x*y :=
  sample_card (larger x).1 (larger y).1

theorem active_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    0 < ((active x y).card : ℝ) := by rw [active_count]; positivity

theorem surface_area {n x y : ℕ} (hn : 1 ≤ n) (hx : n ≤ x) (hy : n ≤ y) :
    (n:ℝ) * missing (active x y) ≤ 15 * ((active x y).card : ℝ) := by
  have m : pad x * pad y ≤ (x+3)*(y+3) := Nat.mul_le_mul (larger x).2 (larger y).2
  have a : n*x ≤ y*x := Nat.mul_le_mul_right x hy
  have b : n*y ≤ x*y := Nat.mul_le_mul_right y hx
  have d : n ≤ x*y := hx.trans (Nat.le_mul_of_pos_right _ (hn.trans hy))
  have nat : n*(3*pad x*pad y) ≤ 15*(3*x*y)+n*(3*x*y) := by
    have mn := Nat.mul_le_mul_left n m
    nlinarith only [mn,a,b,d]
  rw [missing,active_count,site_total,mul_sub,sub_le_iff_le_add]
  exact_mod_cast nat

theorem per_spin {n x y : ℕ} (hn : 1 ≤ n) (hx : n ≤ x) (hy : n ≤ y)
    {C ε v r : ℝ} (pos : 0 ≤ C) (small : 15*C < ε*n)
    (err : |v - (active x y).card * r| ≤ C * missing (active x y)) :
    |v/(active x y).card - r| < ε := by
  have p := active_pos (hn.trans hx) (hn.trans hy)
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_sub' p.ne',abs_div,abs_of_pos p,div_lt_iff₀ p]
  apply lt_of_mul_lt_mul_left _ np.le
  have e := mul_le_mul_of_nonneg_left err np.le
  have b := mul_le_mul_of_nonneg_left (surface_area hn hx hy) pos
  have e' := mul_lt_mul_of_pos_right small p
  linarith only [e,b,e']

end Kagome.Plateau
