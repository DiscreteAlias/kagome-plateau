import Kagome.Color.Data
import Kagome.Expectation
import Kagome.Spin.Words
import Kagome.Spin.Inner

/-! Physical Born averages on the full word space. The deficit identity
does not need the shell estimates, the patch embedding or an energy hypothesis. -/
set_option autoImplicit false
namespace Kagome.Color.Bulk
open Finset Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} (p : Paint u v) (ψ : State (Site T)) {k : ℕ}

theorem sector_total (hk : Sector k ψ) :
    meanCount (fun w => Complex.normSq (ψ w)) (D p) =
      mass ψ * (6 * ((packing T : ℝ) - k)) := by
  unfold meanCount mass
  rw [sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases h : w.card = k
  · rw [← h]
    exact congrArg _ (signed_real p w)
  · simp [hk w h]

theorem born_deficit (hk : Sector k ψ) (unit : mass ψ = 1) :
    meanCount (fun w => Complex.normSq (ψ w)) (D p) =
      6 * ((packing T : ℝ) - k) := by
  rw [sector_total p ψ hk,unit,one_mul]

theorem born_one_extra (hk : Sector (packing T + 1) ψ) (unit : mass ψ = 1) :
    meanCount (fun w => Complex.normSq (ψ w)) (D p) = -6 := by
  rw [born_deficit p ψ hk unit,Nat.cast_add,Nat.cast_one]
  ring

/-- Only words of nonzero amplitude need a hole witness. The same set
of faces at a center is used throughout all the radii of that word. -/
theorem average (hk : Sector k ψ) (unit : mass ψ = 1)
    (sys : SystoleAtLeast u v (100*radius)) (I : Finset (Site T) → T → ℝ)
    (binary : ∀ w x, I w x = 0 ∨ I w x = 1)
    (route : ∀ w, ψ w ≠ 0 → ∃ holes, ActiveBounds p w (I w) holes) :
    meanCount (fun w => Complex.normSq (ψ w)) (F p) / 2^52 -
      2^21 * meanCount (fun w => Complex.normSq (ψ w)) (Z p) -
      2^11 * meanCount (fun w => Complex.normSq (ψ w)) I ≤ 6 * ((packing T : ℝ) - k) := by
  have perWord (w : Finset (Site T)) :
      (2^52 : ℝ)⁻¹ * (Complex.normSq (ψ w) * ∑ x, F p w x)
        - 2^21 * (Complex.normSq (ψ w) * ∑ x, Z p w x)
        - 2^11 * (Complex.normSq (ψ w) * ∑ x, I w x) ≤
          Complex.normSq (ψ w) * ∑ x, D p w x := by
    by_cases z : ψ w = 0
    · simp [z]
    obtain ⟨holes,a⟩ := route w z
    have h := wordCounting (data p w (I w) holes sys (binary w) a)
    change (∑ x, F p w x) / 2^52 - 2^21 * (∑ x, Z p w x) - 2^11 * (∑ x, I w x) ≤
      6 * ((packing T : ℝ) - w.card) at h
    rw [show (∑ x, D p w x) = _ from signed_real p w]
    linarith only [mul_le_mul_of_nonneg_left h (Complex.normSq_nonneg (ψ w))]
  have s := sum_le_sum (s := univ) (fun w _ => perWord w)
  simp only [sum_sub_distrib, ← mul_sum] at s
  rw [← born_deficit p ψ hk unit,div_eq_inv_mul]
  exact s

end Kagome.Color.Bulk
