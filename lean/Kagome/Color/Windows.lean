import Kagome.Color.Support
import Kagome.Color.Volume
import Kagome.Patch

/-! Count actual torus anchors in the translated windows of Guide.
A radius-two ball has at most 19 centers, also on wrapping tori. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic Kagome.Guide

variable {T : Type} [AddCommGroup T] [Fintype T] {u v : T}

theorem ball_mono (u v x : T) {r s : ℕ} (h : r ≤ s) :
    ball u v x r ⊆ ball u v x s :=
  fun _ hy => (mem_ball _ _ _ _ _).mpr (((mem_ball _ _ _ _ _).mp hy).mono h)

theorem window_eq (u v x : T) (r : ℕ) (f : T → ℝ) :
    window (ball u v 0 r) f x = ∑ y ∈ ball u v x r, f y := by
  rw [translated u v x, sum_map]
  rfl

variable [DecidableEq T]

noncomputable def flag (S : Finset T) (x : T) : ℝ := if x ∈ S then 1 else 0

omit [AddCommGroup T] [Fintype T] in
theorem flag_bounds (S : Finset T) (x : T) : 0 ≤ flag S x ∧ flag S x ≤ 1 := by
  unfold flag; split <;> norm_num

theorem window_count (u v x : T) (r : ℕ) (S : Finset T) :
    window (ball u v 0 r) (flag S) x = ((S ∩ ball u v x r).card : ℝ) := by
  rw [window_eq]
  simp only [flag,sum_boole,filter_mem_eq_inter,inter_comm]

variable (p : Paint u v) (w : Finset (Site T)) (τ : ℕ)

theorem abs_local (S D : Finset T)
    (loc : ∀ x ∈ S, signed p w x ≠ 0 → ∃ y ∈ D, Within u v x 2 y) :
    (∑ x ∈ S, |signed p w x|) ≤ 646 * (D.card : ℤ) := by
  have b : ((ball u v 0 2).card : ℤ) ≤ 19 := by exact_mod_cast volume_upper u v 0 2
  exact (absolute_near p w S D loc).trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))

theorem absolute_defect :
    (∑ x, |signed p w x|) ≤
      646 * (((failures p w τ).card : ℤ) + (switches p w τ).card) := by
  rw [← Nat.cast_add,← defect_count]
  apply abs_local
  intro x _ nz
  obtain ⟨y,d,h⟩ := signed_witness p w τ x nz
  exact ⟨y,(mem_marked _ _).mpr h,d⟩

theorem unseeded (x : T) (r s : ℕ) (hs : r+2 ≤ s)
    (clear : ∀ y, Within u v x (r+2) y → ¬ Failed p w y τ) :
    -(646 : ℝ) * window (ball u v 0 s) (flag (switches p w τ)) x ≤
      window (ball u v 0 r) (fun y => (signed p w y : ℝ)) x := by
  let D := switches p w τ ∩ ball u v x s
  have h : (∑ y ∈ ball u v x r, |signed p w y|) ≤ 646 * (D.card : ℤ) := by
    apply abs_local
    intro y hy nz
    obtain ⟨z,d,bad⟩ := signed_witness p w τ y nz
    have close := ((mem_ball _ _ _ _ _).mp hy).append d
    exact ⟨z,mem_inter.mpr ⟨(mem_marked _ _).mpr (bad.resolve_left (clear z close)),
      (mem_ball _ _ _ _ _).mpr (close.mono hs)⟩,d⟩
  have l := (abs_le.mp ((abs_sum_le_sum_abs (signed p w) (ball u v x r)).trans h)).1
  rw [window_count,window_eq,neg_mul]
  exact_mod_cast l

end Kagome.Color
