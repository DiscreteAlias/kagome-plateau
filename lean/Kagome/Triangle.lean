import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Bulk guide, p. 5. One group of n nonreserved occupied triangles, with the
exterior and reserve fixed. Label the specified edge 0 and the alternatives
1 and 2. Amplitudes are arbitrary complex numbers. No factorization is used.
-/

set_option autoImplicit false

namespace Kagome.Triangle

open Complex

theorem squareIdentity (a b c : ℂ) :
    3 * normSq (a+b+c) + 3 * (normSq b + normSq c) - normSq a =
      normSq (a+b+b+c) + normSq (a+b+c+c) + normSq (b-c) := by
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im]
  ring

theorem triangle (a b c : ℂ) :
    normSq a ≤ 3 * normSq (a+b+c) + 3 * (normSq b + normSq c) := by
  rw [← sub_nonneg, squareIdentity]
  exact add_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) (normSq_nonneg _)

abbrev Word (n : ℕ) := Fin n → Fin 3
variable {n : ℕ}

def bit (c : Fin 3) : ℕ := if c = 0 then 0 else 1

def changes (w : Word n) : ℕ := ∑ i, bit (w i)

noncomputable def weight (w : Word n) : ℝ := ((2 : ℝ)^changes w)⁻¹

noncomputable def mass (ψ : Word n → ℂ) (w : Word n) : ℝ :=
  weight w * normSq (ψ w)

/-- Swap the specified letter and c, at coordinate i only. -/
def swapAt (i : Fin n) (c : Fin 3) : Equiv.Perm (Word n) where
  toFun w j := if j = i then Equiv.swap 0 c (w j) else w j
  invFun w j := if j = i then Equiv.swap 0 c (w j) else w j
  left_inv w := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv w := by
    funext j
    by_cases h : j = i <;> simp [h]

theorem swapped (i : Fin n) (c : Fin 3) (w : Word n) :
    swapAt i c w i = c ↔ w i = 0 := by
  change (if i = i then Equiv.swap 0 c (w i) else w i) = c ↔ _
  rw [if_pos rfl]
  exact ⟨fun h => (Equiv.swap 0 c).injective (h.trans (Equiv.swap_apply_left 0 c).symm),
    fun h => h ▸ Equiv.swap_apply_left 0 c⟩

theorem changeCount (i : Fin n) (c : Fin 3) (hc : c ≠ 0) (w : Word n) (hw : w i = 0) :
    changes (swapAt i c w) = changes w + 1 := by
  have h (j : Fin n) : bit (swapAt i c w j) = bit (w j) + (if j = i then 1 else 0) := by
    by_cases hj : j = i
    · subst j
      rw [(swapped i c w).mpr hw, hw]
      simp [bit, hc]
    · simp [swapAt, hj]
  simp only [changes, h, Finset.sum_add_distrib]
  simp

/-- Changing one specified choice halves the weight. -/
theorem twiceWeight (i : Fin n) (c : Fin 3) (hc : c ≠ 0) (w : Word n) (hw : w i = 0) :
    weight w = 2 * weight (swapAt i c w) := by
  unfold weight
  rw [changeCount i c hc w hw, pow_succ, mul_inv_rev]
  ring

/-- Reindex the alternative term by its resulting word. -/
theorem alternative (ψ : Word n → ℂ) (i : Fin n) (c : Fin 3) (hc : c ≠ 0) :
    (∑ w : Word n, if w i = 0 then weight w * normSq (ψ (swapAt i c w)) else 0) =
      ∑ w : Word n, if w i = c then 2 * mass ψ w else 0 := by
  apply Fintype.sum_equiv (swapAt i c)
  intro w
  simp only [swapped]
  by_cases hw : w i = 0
  · rw [if_pos hw, if_pos hw, twiceWeight i c hc w hw, mass, mul_assoc]
  · rw [if_neg hw, if_neg hw]

/-- Each exterior at i is represented once by the word with letter 0 at i.
The factor 1/2 belongs to the one-flip block of the triangle energy. -/
noncomputable def charge (ψ : Word n → ℂ) (i : Fin n) (w : Word n) : ℝ :=
  if w i = 0 then weight w *
    (normSq (ψ w + ψ (swapAt i 1 w) + ψ (swapAt i 2 w)) / 2) else 0

theorem perIndex (ψ : Word n → ℂ) (i : Fin n) :
    ∑ w : Word n, (1 - 7 * (bit (w i) : ℝ)) * mass ψ w ≤ 6 * ∑ w, charge ψ i w := by
  have h (w : Word n) :
      (if w i = 0 then mass ψ w else 0) -
        3 * ((if w i = 0 then weight w * normSq (ψ (swapAt i 1 w)) else 0)
          + (if w i = 0 then weight w * normSq (ψ (swapAt i 2 w)) else 0)) ≤
            6 * charge ψ i w := by
    by_cases hw : w i = 0
    · simp only [charge, mass, if_pos hw]
      have hwgt : 0 ≤ weight w := by unfold weight; positivity
      linarith only [mul_le_mul_of_nonneg_left
        (triangle (ψ w) (ψ (swapAt i 1 w)) (ψ (swapAt i 2 w))) hwgt]
    · simp [hw, charge]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun w _ => h w)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at s
  rw [alternative ψ i 1 (by decide), alternative ψ i 2 (by decide)] at s
  apply le_trans (le_of_eq _) s
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have hc : w i = 0 ∨ w i = 1 ∨ w i = 2 := by omega
  rcases hc with hc | hc | hc <;> simp +decide [hc, bit] <;> ring

/-- The exact coefficient after summing all coordinates, before dividing by n. -/
theorem weighted (ψ : Word n → ℂ) :
    ∑ w : Word n, ((n : ℝ) - 7 * changes w) * mass ψ w ≤
      6 * ∑ i, ∑ w, charge ψ i w := by
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => perIndex ψ i)
  rw [Finset.sum_comm, ← Finset.mul_sum] at s
  apply le_trans (le_of_eq _) s
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [changes]

end Kagome.Triangle
