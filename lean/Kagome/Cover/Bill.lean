import Kagome.Cover.Result

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

open Kagome.Color.Bulk Kagome.Guide
variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable [Fintype T] {B : Tracks u v w} {x : T} {l : ℕ}
  (p : Paint u v) (Q : Flow B x l)

noncomputable def box (u v x : T) (r : ℕ) : Finset (Face T) :=
  ball u v x r ×ˢ (univ : Finset Bool)

omit [DecidableEq T] in
theorem in_box (r : ℕ) (f : Face T) : f ∈ box u v x r ↔ Within u v x r f.1 := by
  simp [box,mem_ball]

noncomputable def bill (r : ℕ) (e : Site T) : ℝ :=
  (∑ f ∈ box u v x r, starLoad u v (delivery p w e) f) -
    ∑ f ∈ box u v x r, Q.give e f

omit [Fintype T] in
theorem global_load (f : Face T) :
    (load u v w (delivery p w) f : ℝ) = ∑ e ∈ w, starLoad u v (delivery p w e) f := by
  rw [load_sum]
  simp [starLoad]

theorem sum_deficit (r : ℕ) :
    window (ball u v 0 r) (D p w) x =
      (∑ f ∈ box u v x r, (1 - received Q f)) - ∑ e ∈ w, bill p Q r e := by
  have eq (y : T) : D p w y = ∑ b : Bool, (1 - (load u v w (delivery p w) (y,b) : ℝ)) := by
    rw [D,signed,deficit,Fintype.sum_bool]
    push_cast
    ring
  rw [window_eq]
  simp_rw [eq]
  have prod : (∑ f ∈ box u v x r, (1 - (load u v w (delivery p w) f : ℝ))) =
      ∑ y ∈ ball u v x r, ∑ b : Bool, (1 - (load u v w (delivery p w) (y,b) : ℝ)) :=
    sum_product _ _ _
  rw [← prod]
  simp only [global_load,received,bill,sum_sub_distrib]
  rw [sum_comm (s := w),sum_comm (s := w)]
  ring

include p in
theorem star_cap (z : T) (S : Finset (Face T)) : ∑ f ∈ S, starLoad u v z f ≤ 6 := by
  rw [← star_total p z]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro f _ _
  rw [starLoad]
  split <;> norm_num

theorem bill_cap {e : Site T} (occ : e ∈ w) (r : ℕ) : bill p Q r e ≤ 6 := by
  apply sub_le_self _ (sum_nonneg (fun f _ => Q.nonneg occ f)) |>.trans
  exact star_cap p _ _

theorem bill_near {e : Site T} {r : ℕ} (occ : e ∈ w) (pos : 0 < bill p Q r e) :
    Within u v x (r+2) (up e) := by
  by_contra off
  have zero : (∑ f ∈ box u v x r, starLoad u v (delivery p w e) f) = 0 := by
    apply sum_eq_zero
    rintro ⟨y,b⟩ hy
    apply if_neg
    intro m
    have h := sender_close ((mem_around _ _ _ _).mp m) (assign_end p (chosen p w) e)
    exact off (((in_box r _).mp hy).append h)
  rw [bill,zero] at pos
  exact (not_lt_of_ge (sum_nonneg (s := box u v x r) (fun f _ => Q.nonneg occ f)))
    (by linarith only [pos])

theorem bill_far (room : Margin B x l) {e : Site T} {r : ℕ} (h4 : 4 ≤ r) (hl : r ≤ l)
    (occ : e ∈ w) (pos : 0 < bill p Q r e) : ¬Within u v x (r-4) (up e) := by
  intro t
  have all : ∑ f ∈ box u v x r, Q.give e f = 6 := by
    rw [← Flow.six p Q occ (t.mono (by omega))]
    apply sum_subset (subset_univ _)
    intro f _ no
    by_contra nz
    exact no ((in_box r _).mpr ((t.append (Q.support room occ nz).2.2).mono (by omega)))
  rw [bill,all] at pos
  exact (not_lt_of_ge (star_cap p _ _)) (sub_pos.mp pos)

end Kagome.Cover
