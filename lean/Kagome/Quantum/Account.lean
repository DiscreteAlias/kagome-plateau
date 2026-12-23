import Kagome.Quantum.Loss

/-! Sum over all scales with the triangle and exterior fixed, then over
ordered pairs. The additional event is charged separately even at level zero. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Color.Bulk
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} (p : Paint u v) (ψ : State (Site T))

noncomputable def spend (a : Hue) (j : ℕ) :=
  ∑ z, ∑ s, ticket (Alert p a z s) j * row ψ z s

theorem regular_sum (a : Hue) (n : ℕ) :
    (∑ j ∈ range n, spend p ψ a j) ≤ 8 * weight (torus u v) ψ := by
  unfold spend
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rows_le u v ψ) (by norm_num : (0:ℝ) ≤ 8))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro s _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (ticket_sum _ _) (row_pos _ _ _)

theorem regular_mass (a b : Hue) (j : ℕ) :
    pairMass p ψ j (2*scale j) a b ≤ 576 * spend p ψ a j +
      loss j (2*scale j) * both p ψ :=
  pair_estimate p ψ j (2*scale j) a b (fun z s => ticket (Alert p a z s) j)
    (fun _ _ => ticket_nonneg _ _) (fun _ g i c => regular_paid g i c rfl rfl)

theorem extra_mass (a b : Hue) :
    pairMass p ψ 0 (3*radius) a b ≤ 576 * weight (torus u v) ψ +
      loss 0 (3*radius) * both p ψ := by
  have h := pair_estimate p ψ 0 (3*radius) a b (fun _ _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ _ c => extra_paid c)
  simp only [one_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (rows_le _ _ _) (by norm_num)) le_rfl)

noncomputable def allMass (n : ℕ) (a b : Hue) :=
  pairMass p ψ 0 (3*radius) a b + ∑ j ∈ range n, pairMass p ψ j (2*scale j) a b

theorem pair_total (n : ℕ) (a b : Hue) :
    allMass p ψ n a b ≤ 5184 * weight (torus u v) ψ + 3 / 2^110 * both p ψ := by
  have h := sum_le_sum (s:=range n) fun j _ => regular_mass p ψ a b j
  rw [sum_add_distrib,← mul_sum,← sum_mul] at h
  have e := mul_le_mul_of_nonneg_right (all_loss n) (both_nonneg p ψ)
  rw [add_mul] at e
  unfold allMass
  linarith only [extra_mass p ψ a b,h,e,regular_sum p ψ a n]

theorem all_pairs (n : ℕ) :
    (∑ a, ∑ b, allMass p ψ n a b) ≤
      46656 * weight (torus u v) ψ + 27 / 2^110 * both p ψ := by
  refine le_trans (sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ)
    fun b _ => pair_total p ψ n a b) ?_
  have h : Fintype.card Hue = 3 := ZMod.card 3
  rw [sum_const,sum_const,card_univ,h,nsmul_eq_mul,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

end Kagome.Quantum
