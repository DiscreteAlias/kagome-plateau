import Kagome.Color.Balls

/-! Integer lifts in a triangular lattice ball. Column a has 2r+1-|a|
vertices. This count is independent of any presentation of the torus. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset

def segment (r : ℕ) := Icc (-(r : ℤ)) (r : ℤ)
def hexagon (r : ℕ) :=
  ((segment r) ×ˢ (segment r)).filter (fun z => (z.1 + z.2).natAbs ≤ r)

theorem segment_size (r : ℕ) : (segment r).card = 2*r+1 := by
  rw [segment,Int.card_Icc]
  omega

theorem segment_moment (r : ℕ) : (∑ a ∈ segment r, a.natAbs) = r*(r+1) := by
  induction r with
  | zero => simp [segment]
  | succ r ih =>
    have expand : segment (r+1) = insert (-((r:ℤ)+1)) (insert ((r:ℤ)+1) (segment r)) := by
      ext z
      simp only [segment,mem_Icc,mem_insert]
      omega
    have l : -((r:ℤ)+1) ∉ insert ((r:ℤ)+1) (segment r) := by
      simp only [mem_insert,segment,mem_Icc]
      omega
    have h : (r:ℤ)+1 ∉ segment r := by simp [segment]
    have a : ((r:ℤ)+1).natAbs = r+1 := by omega
    rw [expand,sum_insert l,sum_insert h,ih,Int.natAbs_neg,a]
    ring

theorem column (r : ℕ) (a : ℤ) (ha : a ∈ segment r) :
    ((segment r).filter (fun b => (a+b).natAbs ≤ r)).card + a.natAbs = 2*r+1 := by
  have eq : (segment r).filter (fun b => (a+b).natAbs ≤ r) =
      Icc (max (-(r:ℤ)) (-r-a)) (min (r:ℤ) (r-a)) := by
    ext b
    simp only [segment,mem_filter,mem_Icc]
    omega
  rw [eq,Int.card_Icc]
  rw [segment,mem_Icc] at ha
  omega

theorem mem_hexagon (r : ℕ) (a b : ℤ) :
    (a,b) ∈ hexagon r ↔ a.natAbs ≤ r ∧ b.natAbs ≤ r ∧ (a+b).natAbs ≤ r := by
  simp only [hexagon,segment,mem_filter,mem_product,mem_Icc]
  omega

theorem hexagon_size (r : ℕ) : (hexagon r).card = 1 + 3*r*(r+1) := by
  have count : (hexagon r).card = ∑ a ∈ segment r,
      ((segment r).filter (fun b => (a+b).natAbs ≤ r)).card := by
    unfold hexagon
    have h := sum_boole (R := ℕ) (fun z : ℤ × ℤ => (z.1+z.2).natAbs ≤ r)
      (segment r ×ˢ segment r)
    rw [Nat.cast_id] at h
    rw [← h,sum_product]
    simp only [sum_boole,Nat.cast_id]
  have h := sum_congr (s₁ := segment r) rfl (fun a ha => column r a ha)
  rw [sum_add_distrib,← count,sum_const,segment_moment,segment_size,smul_eq_mul] at h
  apply Nat.add_right_cancel (m := r*(r+1))
  rw [h]
  ring

end Kagome.Color
