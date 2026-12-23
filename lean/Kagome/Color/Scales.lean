import Kagome.Color.Windows

/-! The radii and all volume obligations used in Guide.PatchData.
The proof bounds the moving volumes between two fixed ones. -/
set_option autoImplicit false
namespace Kagome.Color.Bulk
open Finset Kagome.Projection.Periodic Kagome.Guide

def tau : ℕ := 2^20
def radius : ℕ := tau^5
def inner : ℕ := radius/4
def outer : ℕ := radius+8
def edge (i : ℕ) := radius/2 + 4*tau*i
def middle (i : ℕ) := edge i + 2*tau

theorem end_shell : edge shellCount = radius := by decide

theorem scale_bounds {i : ℕ} (hi : i < shellCount) :
    inner ≤ middle i ∧ radius/2 ≤ middle i ∧ middle i ≤ radius ∧
      middle i + 2 ≤ radius + 4 ∧ radius + 4 ≤ outer := by
  unfold inner middle edge outer radius tau shellCount at *
  omega

variable {T : Type} [AddCommGroup T] [Fintype T] {u v : T}
  (sys : SystoleAtLeast u v (100*radius))

include sys in
theorem inner_min : (9 * 2^40 : ℝ) ≤ (ball u v 0 inner).card := by
  rw [volume_exact sys (by decide : 2*inner < 100*radius)]
  exact_mod_cast (by decide : 9*2^40 ≤ 1 + 3*inner*(inner+1))

theorem outer_max (u v : T) : ((ball u v 0 outer).card : ℝ) ≤ 2^203 := by
  have h := (volume_upper u v 0 outer).trans (by decide : 1 + 3*outer*(outer+1) ≤ 2^203)
  exact_mod_cast h

theorem middle_pos (u v : T) (i : ℕ) : (0 : ℝ) < (ball u v 0 (middle i)).card := by
  have h := card_pos.mpr (show (ball u v 0 (middle i)).Nonempty from
    ⟨0,(mem_ball _ _ _ _ _).mpr (.here _)⟩)
  exact_mod_cast h

include sys in
theorem middle_inner (i : ℕ) (hi : i < shellCount) :
    ((ball u v 0 (middle i)).card : ℝ) ≤ 16 * (ball u v 0 inner).card := by
  have h := card_le_card (ball_mono u v 0 (scale_bounds hi).2.2.1)
  apply le_trans (Nat.cast_le.mpr h)
  rw [volume_exact sys (by decide : 2*radius < 100*radius),
    volume_exact sys (by decide : 2*inner < 100*radius)]
  exact_mod_cast (by decide : 1 + 3*radius*(radius+1) ≤ 16*(1+3*inner*(inner+1)))

include sys in
theorem outer_middle (i : ℕ) (hi : i < shellCount) :
    ((ball u v 0 outer).card : ℝ) ≤ 16 * (ball u v 0 (middle i)).card := by
  have h := card_le_card (ball_mono u v 0 (scale_bounds hi).2.1)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))
  rw [volume_exact sys (by decide : 2*outer < 100*radius),
    volume_exact sys (by decide : 2*(radius/2) < 100*radius)]
  exact_mod_cast (by decide : 1 + 3*outer*(outer+1) ≤ 16*(1+3*(radius/2)*(radius/2+1)))

end Kagome.Color.Bulk
