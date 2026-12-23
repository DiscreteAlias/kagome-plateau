import Kagome.Color.Faces

/-! The two local tests use one star and the three spins on one up face. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type}

def horizontal (x : T) : Site T := .inl x
def vertical (x : T) : Site T := .inr (.inl x)
def diagonal (x : T) : Site T := .inr (.inr x)

theorem anchored (x : T) (e : Site T) :
    up e = x ↔ e = horizontal x ∨ e = vertical x ∨ e = diagonal x := by
  rcases e with y | y | y <;> simp [up,horizontal,vertical,diagonal]

variable [AddCommGroup T] (u v : T)

theorem anchor_face (e : Site T) (x : T) :
    (torus u v).onFace (x,false) e ↔ up e = x := by
  rw [incidents]
  simp only [Prod.mk.injEq,Bool.false_eq_true,and_false,or_false,and_true]
  exact eq_comm

theorem endpoints_h (x : T) :
    (torus u v).src (horizontal x) = x ∧ (torus u v).dst (horizontal x) = x+u := ⟨rfl,rfl⟩
theorem endpoints_v (x : T) :
    (torus u v).src (vertical x) = x+v ∧ (torus u v).dst (vertical x) = x := ⟨rfl,rfl⟩
theorem endpoints_d (x : T) :
    (torus u v).src (diagonal x) = x+u ∧ (torus u v).dst (diagonal x) = x+v := ⟨rfl,rfl⟩

variable {u v} (p : Paint u v)

def HasColor (e : Site T) (a : Hue) : Prop :=
  p.hue ((torus u v).src e) = a ∨ p.hue ((torus u v).dst e) = a

theorem edge_colors (e : Site T) :
    p.hue ((torus u v).src e) ≠ p.hue ((torus u v).dst e) := by
  rcases e with y | y | y
  · change p.hue y ≠ p.hue (y+u)
    rw [(hue_triangle p y).1]
    exact (triple _).1
  · change p.hue (y+v) ≠ p.hue y
    rw [(hue_triangle p y).2.1]
    exact (triple _).2.1.symm
  · change p.hue (y+u) ≠ p.hue (y+v)
    rw [(hue_triangle p y).1,(hue_triangle p y).2.1]
    exact (triple _).2.2

theorem has_iff (e : Site T) (a : Hue) :
    HasColor p e a ↔ ∃ x, Touch u v e x ∧ p.hue x = a := by
  simp [Touch,or_and_right,exists_or,HasColor]

theorem unique_end {e : Site T} {x y : T} (hx : Touch u v e x)
    (hy : Touch u v e y) (eq : p.hue x = p.hue y) : x = y := by
  have h := edge_colors p e
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind

variable [DecidableEq T]

def starAt (u v x : T) : Finset (Site T) :=
  {horizontal x,horizontal (x-u),vertical x,vertical (x-v),diagonal (x-u),diagonal (x-v)}

theorem mem_star (u v x : T) (e : Site T) :
    e ∈ starAt u v x ↔ Touch u v e x := by
  rcases e with y | y | y
  · change Sum.inl y ∈ starAt u v x ↔ x = y ∨ x = y+u
    simp [starAt,horizontal,vertical,diagonal,eq_sub_iff_add_eq]
    grind
  · change Sum.inr (.inl y) ∈ starAt u v x ↔ x = y+v ∨ x = y
    simp [starAt,horizontal,vertical,diagonal,eq_sub_iff_add_eq]
    grind
  · change Sum.inr (.inr y) ∈ starAt u v x ↔ x = y+u ∨ x = y+v
    simp [starAt,horizontal,vertical,diagonal,eq_sub_iff_add_eq]
    grind

include p in
theorem star_size (x : T) : (starAt u v x).card = 6 := by
  obtain ⟨hu,hv,ne⟩ := different_steps p
  have hx : x ≠ x-u := Ne.symm (by simpa using hu)
  have hy : x ≠ x-v := Ne.symm (by simpa using hv)
  have hz : x-u ≠ x-v := fun h => ne (sub_right_injective h)
  simp [starAt,horizontal,vertical,diagonal,hx,hy,hz]

theorem disjoint_stars {x y : T} (ne : x ≠ y) (eq : p.hue x = p.hue y) :
    Disjoint (starAt u v x) (starAt u v y) := by
  refine disjoint_left.mpr fun e hx hy => ne ?_
  exact unique_end p ((mem_star _ _ _ _).mp hx) ((mem_star _ _ _ _).mp hy) eq

theorem disjoint_faces {x y : T} (ne : x ≠ y) (eq : p.hue x = p.hue y) :
    Disjoint (around u v x) (around u v y) := by
  apply disjoint_left.mpr
  intro f hx hy
  exact ne ((rainbow p f _).unique ⟨(mem_around _ _ _ _).mp hx,eq⟩
    ⟨(mem_around _ _ _ _).mp hy,rfl⟩)

end Kagome.Color
