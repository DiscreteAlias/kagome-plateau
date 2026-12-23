import Kagome.Color.Periods

/-! Physical faces, corners and incidence on both orientations.
A down face has its own label even if a short period identifies vertices
of different faces. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] (u v : T)

/-- Either endpoint, in the orientation of the physical periodic model. -/
def Touch (e : Site T) (x : T) : Prop :=
  x = (torus u v).src e ∨ x = (torus u v).dst e

variable [DecidableEq T]

def corners (f : Face T) : Finset T :=
  {if f.2 then f.1 + u + v else f.1, f.1 + u, f.1 + v}

def around (x : T) : Finset (Face T) :=
  {(x,false),(x-u,false),(x-v,false),(x-v-u,true),(x-u,true),(x-v,true)}

theorem mem_around (x : T) (f : Face T) : f ∈ around u v x ↔ x ∈ corners u v f := by
  rcases f with ⟨y,b⟩
  cases b <;> simp [around,corners,eq_sub_iff_add_eq] <;> grind

theorem corners_physical (f : Face T) :
    corners u v f =
      {(torus u v).src ((torus u v).a f),(torus u v).src ((torus u v).b f),
        (torus u v).src ((torus u v).c f)} := by
  rcases f with ⟨y,b⟩
  cases b
  · rfl
  · change ({y+u+v,y+u,y+v} : Finset T) = {y+v,y+u+v,y+u}
    ext z
    simp only [mem_insert,mem_singleton]
    tauto

theorem touch_face (f : Face T) (e : Site T) (he : (torus u v).onFace f e)
    (x : T) (hx : Touch u v e x) : x ∈ corners u v f := by
  rw [corners_physical]
  rcases he with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;>
    simp [(torus u v).ab,(torus u v).bc,(torus u v).ca]

variable {u v} (p : Paint u v)

theorem triple (a : Hue) : a ≠ a+1 ∧ a ≠ a+(-1) ∧ a+1 ≠ a+(-1) := by
  exact (by decide : ∀ h : Hue, h ≠ h+1 ∧ h ≠ h+(-1) ∧ h+1 ≠ h+(-1)) a

omit [DecidableEq T] in
theorem hue_triangle (x : T) :
    p.hue (x+u) = p.hue x + 1 ∧ p.hue (x+v) = p.hue x + (-1) ∧
      p.hue (x+u+v) = p.hue x := by
  simp [p.east,p.north]

include p in
theorem corners_size (f : Face T) : (corners u v f).card = 3 := by
  obtain ⟨hu,hv,ne⟩ := different_steps p
  obtain ⟨x,b⟩ := f
  have h₁ : x+u ≠ x+v := fun h => ne (add_left_cancel h)
  have h₂ : x+u+v ≠ x+v := by rw [add_right_comm]; simpa using hu
  cases b
  · simp [corners,hu,hv,h₁]
  · simp [corners,h₂,h₁,hv]

include p in
theorem around_size (x : T) : (around u v x).card = 6 := by
  obtain ⟨hu,hv,ne⟩ := different_steps p
  have h₁ : x-u ≠ x-v := fun h => ne (sub_right_injective h)
  have h₂ : x-v-u ≠ x-u := by rw [sub_right_comm]; simpa using hv
  have h₃ : x ≠ x-u := by exact Ne.symm (by simpa using hu)
  have h₄ : x ≠ x-v := by exact Ne.symm (by simpa using hv)
  simp [around,h₁,h₂,h₃,h₄,hu]

theorem rainbow (f : Face T) (a : Hue) :
    ∃! x, x ∈ corners u v f ∧ p.hue x = a := by
  obtain ⟨y,b⟩ := f
  let z := if b then y+u+v else y
  obtain ⟨hu,hv,hw⟩ := hue_triangle p y
  have hz : p.hue z = p.hue y := by unfold z; split <;> simp only [hw]
  obtain ⟨h₁,h₂,h₃⟩ := triple (p.hue y)
  have choices : ∀ c a : Hue, c = a ∨ c+1 = a ∨ c+(-1) = a := by decide
  change ∃! x, x ∈ ({z,y+u,y+v} : Finset T) ∧ p.hue x = a
  simp only [mem_insert,mem_singleton]
  rcases choices (p.hue y) a with e | e | e
  · refine ⟨z,⟨.inl rfl,hz.trans e⟩,?_⟩
    grind
  · refine ⟨y+u,⟨.inr (.inl rfl),hu.trans e⟩,?_⟩
    grind
  · refine ⟨y+v,⟨.inr (.inr rfl),hv.trans e⟩,?_⟩
    grind

end Kagome.Color
