import Kagome.Cover.Packing

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}

omit [DecidableEq T] in
theorem hinge {x y : T} (h : Adj u v x y) :
    ∃ z, Within u v x 1 z ∧ (x = z ∨ x = z+u ∨ x = z+v) ∧
      (y = z ∨ y = z+u ∨ y = z+v) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨x,.here _,.inl rfl,.inr (.inl rfl)⟩
  · exact ⟨x-u,Adj.one (by simp [Adj]),.inr (.inl (sub_add_cancel x u).symm),.inl rfl⟩
  · exact ⟨x,.here _,.inl rfl,.inr (.inr rfl)⟩
  · exact ⟨x-v,Adj.one (by simp [Adj]),.inr (.inr (sub_add_cancel x v).symm),.inl rfl⟩
  · exact ⟨x-v,Adj.one (by simp [Adj]),.inr (.inr (sub_add_cancel x v).symm),
      .inr (.inl (by rw [add_sub_right_comm]))⟩
  · exact ⟨x-u,Adj.one (by simp [Adj]),.inr (.inl (sub_add_cancel x u).symm),
      .inr (.inr (by rw [add_sub_right_comm]))⟩

omit [DecidableEq T] in
theorem shared {x z : T} (h : x = z ∨ x = z+u ∨ x = z+v) :
    ∃ e, (torus u v).onFace (x,false) e ∧ (torus u v).onFace (z,true) e := by
  rcases h with rfl|rfl|rfl
  · exact ⟨diagonal x,.inr (.inl rfl),.inr (.inr rfl)⟩
  · exact ⟨vertical (z+u),.inr (.inr rfl),.inr (.inl rfl)⟩
  · exact ⟨horizontal (z+v),.inl rfl,.inl rfl⟩

variable (p : Paint u v) (A : Tiles u v w) {x : T} {r : ℕ}

def Solid (x : T) (r : ℕ) : Prop :=
  ∀ y, Within u v x r y → ∀ b, Full A (y,b)

theorem step_color {y z : T} {a : Hue} (h : Adj u v y z)
    (hy : Colored p A (y,false) a) (hz : Full A (z,false))
    (near : ∀ b, Within u v y 1 b → Full A (b,true)) : Colored p A (z,false) a := by
  obtain ⟨b,d,f,g⟩ := hinge h
  obtain ⟨l,hl⟩ := full_color A p (near _ d)
  obtain ⟨c,hc⟩ := full_color A p hz
  obtain ⟨e,ef,eg⟩ := shared f
  obtain ⟨t,tf,tg⟩ := shared g
  rwa [(agree A p hy hl ef eg),(agree A p hc hl tf tg).symm]

theorem propagate (solid : Solid A x r) {a : Hue} (h : Colored p A (x,false) a)
    (y : T) (d : Within u v x r y) : Colored p A (y,false) a := by
  induction d with
  | here => exact h
  | step walk step ih =>
    have sub := fun z (hz : Within u v x _ z) => solid z (hz.mono (Nat.le_succ _))
    exact step_color p A step (ih sub) (solid _ (.step walk step) false)
      (fun b near => solid b (walk.append near) true)

theorem rigidity (solid : Solid A x r) :
    ∃ a, PassBall p w a x r ∧
      ∀ e ∈ w, Within u v x r (up e) → ∃ z, A.ring e z ∧ p.hue z = a := by
  obtain ⟨a,h⟩ := full_color A p (solid _ (.here _) false)
  have cover := propagate p A solid h
  refine ⟨a,fun y d => tests A p (cover y d),?_⟩
  intro e he d
  obtain ⟨z,m,rng,c,hz⟩ := cover _ d
  have eq := A.occupied rng c he ((anchor_face _ _ _ _).mpr rfl)
  exact ⟨z,eq.symm ▸ rng,hz⟩

theorem hole_witness (h : Failed p w x r) :
    ∃ y, Within u v x r y ∧ ∃ b, ¬Full A (y,b) := by
  by_contra! bad
  obtain ⟨a,f,_⟩ := rigidity p A (x := x) (r := r) bad
  exact h ⟨a,f⟩

end Kagome.Cover
