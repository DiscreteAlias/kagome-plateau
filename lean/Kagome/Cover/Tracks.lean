import Kagome.Cover.Packing

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

variable {T : Type} [AddCommGroup T] {u v : T}
  {w : Finset (Site T)}

/-- The image of routed grid chains in physical coordinates. The domain
records exactly which faces are in the chart, including near the rim. -/
structure Tracks (u v : T) (w : Finset (Site T)) where
  domain : Face T → Prop
  uses : Site T → Site T → Prop
  start : ∀ {e f}, e ∈ w → domain f → (torus u v).onFace f e → uses e e
  unique : ∀ {e d f i j}, domain f → (torus u v).onFace f i → (torus u v).onFace f j →
    uses e i → uses d j → e = d
  paired : ∀ {e i f}, uses e i → domain f → (torus u v).onFace f i →
    Two (fun j => (torus u v).onFace f j ∧ uses e j)
  linked : ∀ {e} (P : Site T → Prop), P e →
    (∀ {i j f}, domain f → (torus u v).onFace f i → (torus u v).onFace f j →
      uses e i → uses e j → (P i ↔ P j)) → ∀ d, uses e d → P d

variable [DecidableEq T] (B : Tracks u v w) (x : T) (l : ℕ)

/-- An elementary route from an included sender crosses exactly the six
edges of the star. Requiring the surrounding faces excludes a clipped rim. -/
structure Ring (e : Site T) (z : T) : Prop where
  occ : e ∈ w
  near : Within u v x l (up e)
  center : Touch u v e z
  sides : ∀ d, B.uses e d ↔ Touch u v d z
  interior : ∀ f, z ∈ corners u v f → B.domain f

variable {B x l} {e d : Site T} {z y : T} {f : Face T}

theorem incident_spin (c : z ∈ corners u v f) :
    ∃ i, (torus u v).onFace f i ∧ Touch u v i z := by
  rw [corners_physical] at c
  simp only [mem_insert,mem_singleton] at c
  rcases c with rfl|rfl|rfl
  · exact ⟨_,.inl rfl,.inl rfl⟩
  · exact ⟨_,.inr (.inl rfl),.inl rfl⟩
  · exact ⟨_,.inr (.inr rfl),.inl rfl⟩

theorem Ring.visits (h : Ring B x l e z) (c : z ∈ corners u v f) :
    (torus u v).visits (B.uses e) f := by
  obtain ⟨i,g,t⟩ := incident_spin c
  exact ⟨i,g,(h.sides _).mpr t⟩

theorem Ring.owner (h : Ring B x l e z) (c : z ∈ corners u v f) (hd : d ∈ w)
    (onF : (torus u v).onFace f d) : d = e := by
  obtain ⟨i,hi,t⟩ := h.visits c
  have dom := h.interior _ c
  exact B.unique dom onF hi (B.start hd dom onF) t

theorem Ring.star (h : Ring B x l e z) (hd : d ∈ w) (t : Touch u v d z) : d = e := by
  have onF := (anchor_face u v d (up d)).mpr rfl
  exact h.owner (touch_face u v _ d onF _ t) hd onF

variable (p : Paint u v)
include p in
theorem Ring.center_unique (h : Ring B x l e z) (k : Ring B x l e y) : z = y := by
  have eq (i : Site T) (t : Touch u v i z) : Touch u v i y :=
    (k.sides i).mp ((h.sides i).mpr t)
  have a : y = z ∨ y = z+u := eq (horizontal z) (.inl rfl)
  have b : y = z+v ∨ y = z := eq (vertical z) (.inr rfl)
  obtain ⟨_,_,ne⟩ := different_steps p
  rcases a with a|a
  · exact a.symm
  rcases b with b|b
  · exact (ne (add_left_cancel (a.symm.trans b))).elim
  · exact b.symm

include p in
theorem Ring.distinct (h : Ring B x l e z) (k : Ring B x l d y)
    (c : z ∈ corners u v f) (m : y ∈ corners u v f) : z = y := by
  obtain ⟨i,hi,t⟩ := h.visits c
  obtain ⟨j,hj,s⟩ := k.visits m
  have eq := B.unique (h.interior _ c) hi hj t s
  subst d
  exact Ring.center_unique p h k

def tiles (B : Tracks u v w) (x : T) (l : ℕ) : Tiles u v w where
  ring := Ring B x l
  mark h := ⟨h.occ,h.center⟩
  single h := h.star
  occupied h := h.owner
  exclusive := Ring.distinct p

end Kagome.Cover
