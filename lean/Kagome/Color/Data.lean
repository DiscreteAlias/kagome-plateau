import Kagome.Color.Holes

/-! The precise remaining geometric inputs to the bulk word estimate.
Only active centers need these hypotheses. -/
set_option autoImplicit false
namespace Kagome.Color.Bulk
open Finset Kagome.Projection.Periodic Kagome.Guide

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} (p : Paint u v) (w : Finset (Site T))
  (I : T → ℝ) (holes : T → Finset (Face T))

structure ActiveBounds : Prop where
  cover : ∀ i < shellCount, ∀ x, Active p w I x →
    window (ball u v 0 inner) (F p w) x ≤ 9 * 2^40 * H p w I holes i x
  compare : ∀ i < shellCount, ∀ x, Active p w I x →
    H p w I holes i x / 4 - 162 * 2^40 * (H p w I holes (i+1) x - H p w I holes i x)
      - 2^17 * window (ball u v 0 outer) (Z p w) x ≤
        window (ball u v 0 (middle i)) (D p w) x

omit [Fintype T] in
theorem window_floor (s : Finset T) (x : T) :
    -(34:ℝ) * s.card ≤ window s (D p w) x := by
  have h : ∑ _y ∈ s, (-34:ℝ) ≤ window s (D p w) x := by
    apply sum_le_sum
    intro y _
    unfold D
    exact_mod_cast (abs_le.mp (signed_bound p w (x+y))).1
  simpa only [sum_const, nsmul_eq_mul,mul_comm] using h

theorem window_cap {i : ℕ} (hi : i < shellCount) (x : T) :
    window (ball u v 0 inner) (F p w) x ≤ (ball u v 0 (middle i)).card := by
  have h : window (ball u v 0 inner) (F p w) x ≤ ∑ _y ∈ ball u v 0 inner, (1:ℝ) :=
    sum_le_sum fun _ _ => (F_bounds _ _ _).2
  simp only [sum_const, nsmul_eq_mul,mul_one] at h
  exact h.trans (Nat.cast_le.mpr (card_le_card (ball_mono _ _ _ (scale_bounds hi).1)))

variable (binary : ∀ x, I x = 0 ∨ I x = 1) (ab : ActiveBounds p w I holes)

include binary ab in
theorem local_estimate (i : ℕ) (hi : i < shellCount) (x : T) :
    (72 * 2^40 : ℝ)⁻¹ * window (ball u v 0 inner) (F p w) x
      + (8 : ℝ)⁻¹ * H p w I holes i x
      - 162 * 2^40 * (H p w I holes (i+1) x - H p w I holes i x)
      - 2^17 * window (ball u v 0 outer) (Z p w) x
      - 2^11 * (ball u v 0 (middle i)).card * I x ≤
        window (ball u v 0 (middle i)) (D p w) x := by
  by_cases a : Active p w I x
  · rw [a.1]
    linarith only [ab.cover i hi x a, ab.compare i hi x a]
  have off (j) : H p w I holes j x = 0 := if_neg a
  rw [off i,off (i+1)]
  rcases binary x with h|h
  · have clear : ¬Seed p w x := fun s => a ⟨h,s⟩
    rw [unseeded_zero p w x clear,h]
    linarith only [unseeded_cost p w x clear i hi]
  · rw [h]
    have z : 0 ≤ window (ball u v 0 outer) (Z p w) x :=
      sum_nonneg fun _ _ => Z_pos _ _ _
    linarith only [z, window_floor p w (ball u v 0 (middle i)) x,
      window_cap p w hi x, Nat.cast_nonneg (α := ℝ) (ball u v 0 (middle i)).card]

noncomputable def data (sys : SystoleAtLeast u v (100*radius))
    (binary : ∀ x, I x = 0 ∨ I x = 1) (ab : ActiveBounds p w I holes) :
    PatchData T (packing T) w.card where
  F := F p w
  Z := Z p w
  I := I
  d := D p w
  H := H p w I holes
  inner := ball u v 0 inner
  outer := ball u v 0 outer
  ball i := ball u v 0 (middle i)
  hF x := (F_bounds p w x).1
  hZ := Z_pos p w
  hI x := by rcases binary x with h|h <;> simp [h]
  hH := H_pos p w I holes
  balance := signed_real p w
  inner_min := inner_min sys
  outer_max := outer_max u v
  vpos i _ := middle_pos u v i
  vinner := middle_inner sys
  vouter := outer_middle sys
  last := last p w I holes
  localBound := local_estimate p w I holes binary ab

end Kagome.Color.Bulk
