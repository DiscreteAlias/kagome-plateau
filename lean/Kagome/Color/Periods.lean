import Kagome.Projection.Bonds
import Mathlib.Data.ZMod.Basic

/-! Descent from integer lifts to the actual triangular quotient.
No rectangular basis, color class cardinality or systole is assumed. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

abbrev Hue := ZMod 3

theorem hues : ∀ a : Hue, a = 0 ∨ a = 1 ∨ a = -1 := by decide

variable {T : Type} [AddCommGroup T] (u v : T)

/-- A presentation by two steps. A finite group with this property is a
finite quotient of the triangular lattice. -/
def Generated : Prop := ∀ x : T, ∃ a b : ℤ, x = a • u + b • v

/-- Every period preserves the prescribed coloring. -/
def Compatible : Prop := ∀ a b : ℤ, a • u + b • v = 0 → (3 : ℤ) ∣ a - b

structure Paint where
  hue : T →+ Hue
  east : hue u = 1
  north : hue v = -1

variable {u v}

theorem common_lift (h : Compatible u v) {a b c d : ℤ}
    (e : a • u + b • v = c • u + d • v) : (a : Hue) - b = (c : Hue) - d := by
  have z : (a-c) • u + (b-d) • v = 0 := by
    rw [sub_smul,sub_smul,sub_add_sub_comm,e,sub_self]
  have hz : (((a-c)-(b-d) : ℤ) : Hue) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by simpa using h _ _ z)
  push_cast at hz
  rw [sub_sub_sub_comm] at hz
  exact sub_eq_zero.mp hz

theorem exists_paint (g : Generated u v) (h : Compatible u v) : Nonempty (Paint u v) := by
  choose a b lift using g
  let f (x : T) : Hue := a x - (b x : Hue)
  have eval (i j : ℤ) : f (i • u + j • v) = (i : Hue) - j :=
    common_lift h (lift _).symm
  have add (x y : T) : f (x+y) = f x + f y := by
    have e : x + y = (a x+a y) • u + (b x+b y) • v := by
      rw [add_smul,add_smul,add_add_add_comm,← lift,← lift]
    rw [e,eval]
    unfold f
    push_cast
    ring
  have zero : f 0 = 0 := by simpa using eval 0 0
  refine ⟨⟨⟨⟨f,zero⟩,add⟩,?_,?_⟩⟩
  · change f u = 1
    simpa using eval 1 0
  · change f v = -1
    simpa using eval 0 1

noncomputable def paint (g : Generated u v) (h : Compatible u v) : Paint u v :=
  Classical.choice (exists_paint g h)

variable (p : Paint u v)

theorem hue_lift (a b : ℤ) : p.hue (a • u + b • v) = (a : Hue) - b := by
  rw [map_add,map_zsmul,map_zsmul,p.east,p.north,zsmul_eq_mul,zsmul_eq_mul]
  ring

include p in
theorem paint_compatible : Compatible u v := by
  intro a b hz
  have e := hue_lift p a b
  rw [hz,map_zero] at e
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) 3).mp (by rw [Int.cast_sub]; exact e.symm)
  simpa using q

theorem descent (g : Generated u v) : Compatible u v ↔ Nonempty (Paint u v) :=
  ⟨exists_paint g,fun ⟨z⟩ => paint_compatible z⟩

theorem unique_hue (g : Generated u v) (r : Paint u v) : p.hue = r.hue := by
  ext x
  obtain ⟨a,b,rfl⟩ := g x
  rw [hue_lift,hue_lift]

theorem hue_onto (a : Hue) : ∃ y, p.hue y = a := by
  rcases hues a with rfl | rfl | rfl
  · exact ⟨0,map_zero _⟩
  · exact ⟨u,p.east⟩
  · exact ⟨v,p.north⟩

include p in
theorem different_steps : u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have h := p.east
    rw [congrArg p.hue e,map_zero] at h
    exact (by decide : (0 : Hue) ≠ 1) h
  · have h := p.north
    rw [congrArg p.hue e,map_zero] at h
    exact (by decide : (0 : Hue) ≠ -1) h
  · have h := p.east
    rw [congrArg p.hue e,p.north] at h
    exact (by decide : (-1 : Hue) ≠ 1) h

variable [Fintype T]

def fiber (a : Hue) : Finset T := univ.filter (fun x => p.hue x = a)

theorem fiber_equal (a b : Hue) : (fiber p a).card = (fiber p b).card := by
  obtain ⟨t,ht⟩ := hue_onto p (b - a)
  have equiv (x : T) : p.hue (x+t) = b ↔ p.hue x = a := by
    rw [map_add,ht,add_sub_left_comm,add_eq_left,sub_eq_zero]
  have sums := Equiv.sum_comp (Equiv.addRight t) (fun x => if p.hue x = b then 1 else 0 : T → ℕ)
  change (∑ x, if p.hue (x+t) = b then 1 else 0) = _ at sums
  simpa only [fiber,equiv,sum_boole,Nat.cast_id] using sums

theorem thrice (a : Hue) : Fintype.card T = 3 * (fiber p a).card := by
  calc
    Fintype.card T = ∑ x : T, ∑ b : Hue, if p.hue x = b then (1 : ℕ) else 0 := by simp
    _ = ∑ _b : Hue, (fiber p a).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_boole,Nat.cast_id]
      exact fiber_equal p b a
    _ = _ := by rw [sum_const,card_univ,ZMod.card,smul_eq_mul]

def packing (T : Type) [Fintype T] := Fintype.card T / 3

theorem fiber_size (a : Hue) : (fiber p a).card = packing T := by
  unfold packing
  rw [thrice p a]
  omega

include p in
theorem centers : Fintype.card T = 3 * packing T := by rw [← fiber_size p 0,← thrice]

include p in
theorem spins : Fintype.card (Site T) = 9 * packing T := by
  simp only [Site,Fintype.card_sum,centers p]
  omega

end Kagome.Color
