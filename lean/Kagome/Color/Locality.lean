import Kagome.Color.Stars
import Kagome.Color.Balls

/-! Anchors are the unique up faces containing the spins. The fourth
corner of a cell is two steps away, but its potential senders have
anchors in the same two-step ball. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] {u v x y : T} {e : Site T}

theorem Touch.anchor (h : Touch u v e x) :
    up e = x ∨ up e = x-u ∨ up e = x-v := by
  classical
  have m := touch_face u v (up e,false) e ((anchor_face _ _ _ _).mpr rfl) x h
  simp only [corners, Bool.false_eq_true,if_false,mem_insert,mem_singleton] at m
  simp only [eq_sub_iff_add_eq]
  grind

theorem Touch.close (h : Touch u v e x) : Within u v x 1 (up e) := by
  rcases h.anchor with h'|h'|h' <;> rw [h']
  · exact .here _
  · exact Adj.one (by simp [Adj])
  · exact Adj.one (by simp [Adj])

variable [DecidableEq T]

theorem corner_close {b : Bool} (hx : x ∈ corners u v (y,b)) : Within u v y 2 x := by
  have hu : Adj u v y (y+u) := .inl rfl
  have hv : Adj u v y (y+v) := by simp [Adj]
  have h : Within u v y 2 (y+u+v) := .step hu.one (by simp [Adj])
  cases b <;> simp [corners] at hx <;> rcases hx with rfl|rfl|rfl <;>
    first | exact .here _ | exact h | exact hu.one.mono (by decide) |
      exact hv.one.mono (by decide)

theorem sender_close {b : Bool} (hx : x ∈ corners u v (y,b)) (he : Touch u v e x) :
    Within u v y 2 (up e) := by
  rcases he.anchor with hz|hz|hz
  · rw [hz]; exact corner_close hx
  · have eq : y+u+v-u = y+v := by rw [add_right_comm,add_sub_cancel_right]
    rw [hz]
    cases b <;> simp [corners] at hx <;> rcases hx with hx|hx|hx <;> rw [hx] <;>
      (try simp only [eq,add_sub_cancel_right]) <;>
      first | exact .here _ | exact (Adj.one (by simp [Adj])).mono (by decide)
  · rw [hz]
    cases b <;> simp [corners] at hx <;> rcases hx with hx|hx|hx <;> rw [hx] <;>
      (try simp only [add_sub_cancel_right]) <;>
      first | exact .here _ | exact (Adj.one (by simp [Adj])).mono (by decide)

end Kagome.Color
