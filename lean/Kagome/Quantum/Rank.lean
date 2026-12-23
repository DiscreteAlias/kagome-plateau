import Kagome.Tail
import Kagome.Counting
import Kagome.Projection.Bonds

/-! Sum the dyadic discounts for four interleaved sequences of scales.
The telescoping argument holds for any predicate and any finite cutoff. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset

noncomputable def past (A : ℕ → Prop) (j : ℕ) : Finset ℕ := by
  classical
  exact (range j).filter fun i => A i ∧ i % 4 = j % 4

variable (A : ℕ → Prop)

theorem past_iff (i j : ℕ) :
    i ∈ past A j ↔ i < j ∧ A i ∧ i % 4 = j % 4 := by
  classical
  simp [past]

noncomputable def decay (j : ℕ) : ℝ := ((2:ℝ)^(past A j).card)⁻¹

noncomputable def ticket (j : ℕ) : ℝ := by
  classical
  exact if A j then decay A j else 0

theorem decay_nonneg (j : ℕ) : 0 ≤ decay A j := by unfold decay; positivity
theorem ticket_nonneg (j : ℕ) : 0 ≤ ticket A j := by
  unfold ticket
  split
  · exact decay_nonneg _ _
  · exact le_rfl

theorem decay_le_one (j : ℕ) : decay A j ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem ticket_step (j : ℕ) :
    ticket A j ≤ 2 * decay A j - 2 * decay A (j+4) := by
  classical
  have sub : past A j ⊆ past A (j+4) := by
    intro i hi
    obtain ⟨lt,a,m⟩ := (past_iff A i j).mp hi
    exact (past_iff _ _ _).mpr ⟨by omega,a,by omega⟩
  unfold ticket
  split
  · rename_i h
    have s : insert j (past A j) ⊆ past A (j+4) :=
      insert_subset ((past_iff _ _ _).mpr ⟨by omega,h,by omega⟩) sub
    have le := card_le_card s
    rw [card_insert_of_notMem (show j ∉ past A j by simp [past_iff])] at le
    have bound : decay A (j+4) ≤ ((2:ℝ)^((past A j).card+1))⁻¹ := by
      unfold decay
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_right₀ (by norm_num) le)
    rw [pow_succ,mul_inv_rev] at bound
    unfold decay at *
    linarith only [bound]
  · have bound : decay A (j+4) ≤ decay A j := by
      unfold decay
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      exact pow_le_pow_right₀ (by norm_num) (card_le_card sub)
    linarith only [bound]

theorem ticket_sum (n : ℕ) : (∑ j ∈ range n, ticket A j) ≤ 8 := by
  have s := sum_le_sum (s := range n) (fun j _ => ticket_step A j)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at s
  have t := sum_range_add (decay A) n 4
  rw [add_comm n 4,sum_range_add] at t
  have h := sum_le_sum (s := range 4) (fun j _ => decay_le_one A j)
  have pos := sum_nonneg (s := range 4) (fun j _ => decay_nonneg A (n+j))
  norm_num only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at h
  have e : (∑ i ∈ range n, decay A (i+4)) = ∑ i ∈ range n, decay A (4+i) :=
    sum_congr rfl fun i _ => by rw [add_comm i 4]
  linarith only [s,t,h,pos,e]

end Kagome.Quantum
