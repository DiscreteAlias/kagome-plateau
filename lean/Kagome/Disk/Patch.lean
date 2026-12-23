import Mathlib.Data.Fintype.Basic

/-!
Combinatorial patch. Directed spin edges are globally oriented. The three
edges of each face can be read in cyclic order, with either orientation
of that face. A cut is the Boolean characteristic function of a vertex set.
The local parity proof needs no global topology or bound on the size.
-/

set_option autoImplicit false

namespace Kagome.Disk

structure Patch (V E F : Type*) where
  src : E → V
  dst : E → V
  a : F → E
  b : F → E
  c : F → E
  ab : ∀ f, dst (a f) = src (b f)
  bc : ∀ f, dst (b f) = src (c f)
  ca : ∀ f, dst (c f) = src (a f)
  dab : ∀ f, a f ≠ b f
  dbc : ∀ f, b f ≠ c f
  dca : ∀ f, c f ≠ a f

variable {V E F : Type*}

def Patch.onFace (P : Patch V E F) (f : F) (e : E) : Prop :=
  e = P.a f ∨ e = P.b f ∨ e = P.c f

def Patch.cross (P : Patch V E F) (A : V → Bool) (e : E) : Prop :=
  A (P.src e) ≠ A (P.dst e)

def Patch.visits (P : Patch V E F) (S : E → Prop) (f : F) : Prop :=
  ∃ e, P.onFace f e ∧ S e

def Two {X : Type*} (p : X → Prop) : Prop :=
  ∃ x y, x ≠ y ∧ ∀ z, p z ↔ z = x ∨ z = y

/-- A disk patch has one or two incident faces per spin and two distinct
spins share at most one face. Boundary spins have exactly one incident face. -/
structure Regular (P : Patch V E F) : Prop where
  covered : ∀ e, ∃ f, P.onFace f e
  atMostTwo : ∀ e f g h, P.onFace f e → P.onFace g e → P.onFace h e →
    f = g ∨ f = h ∨ g = h
  common : ∀ e d f g, e ≠ d → P.onFace f e → P.onFace f d →
    P.onFace g e → P.onFace g d → f = g

def Patch.rim (P : Patch V E F) (e : E) : Prop := ∃! f, P.onFace f e

theorem onTriangle (P : Patch V E F) (A : V → Bool) (f : F) (e : E) :
    (P.onFace f e ∧ P.cross A e) ↔
      (e = P.a f ∧ A (P.src (P.a f)) ≠ A (P.src (P.b f))) ∨
      (e = P.b f ∧ A (P.src (P.b f)) ≠ A (P.src (P.c f))) ∨
      (e = P.c f ∧ A (P.src (P.c f)) ≠ A (P.src (P.a f))) := by
  unfold Patch.onFace Patch.cross
  rw [or_and_right, or_and_right]
  grind [Patch.ab, Patch.bc, Patch.ca]

/-- If a cut visits a triangle, exactly two different sides cross it. -/
theorem twoSides (P : Patch V E F) (A : V → Bool) (f : F)
    (hit : P.visits (P.cross A) f) :
    Two (fun e => P.onFace f e ∧ P.cross A e) := by
  obtain ⟨d, hd⟩ := hit
  rw [onTriangle] at hd
  unfold Two
  simp_rw [onTriangle]
  generalize A (P.src (P.a f)) = x at hd ⊢
  generalize A (P.src (P.b f)) = y at hd ⊢
  generalize A (P.src (P.c f)) = z at hd ⊢
  cases x <;> cases y <;> cases z <;> simp at hd ⊢
  all_goals
    first
    | exact ⟨P.a f, P.b f, P.dab f, fun _ => Iff.rfl⟩
    | exact ⟨P.a f, P.c f, (P.dca f).symm, fun _ => Iff.rfl⟩
    | exact ⟨P.b f, P.c f, P.dbc f, fun _ => Iff.rfl⟩

theorem mate (P : Patch V E F) {A : V → Bool} {e : E} {f : F}
    (he : P.cross A e) (hf : P.onFace f e) :
    ∃! d, d ≠ e ∧ P.onFace f d ∧ P.cross A d := by
  obtain ⟨u, v, huv, hs⟩ := twoSides P A f ⟨e, hf, he⟩
  rcases (hs e).mp ⟨hf, he⟩ with rfl | rfl
  · refine ⟨v, ⟨huv.symm, (hs v).mpr (.inr rfl)⟩, ?_⟩
    exact fun y hy => ((hs y).mp hy.2).resolve_left hy.1
  · refine ⟨u, ⟨huv, (hs u).mpr (.inl rfl)⟩, ?_⟩
    exact fun y hy => ((hs y).mp hy.2).resolve_right hy.1

/-- Two edge-disjoint cuts cannot use the same triangular face. -/
theorem exclusive (P : Patch V E F) {A B : V → Bool}
    (sep : ∀ e, P.cross A e → P.cross B e → False) {f : F}
    (ha : P.visits (P.cross A) f) (hb : P.visits (P.cross B) f) : False := by
  obtain ⟨x, y, hxy, hs⟩ := twoSides P A f ha
  obtain ⟨u, v, huv, ht⟩ := twoSides P B f hb
  obtain ⟨hx, ax⟩ := (hs x).mpr (.inl rfl)
  obtain ⟨hy, ay⟩ := (hs y).mpr (.inr rfl)
  obtain ⟨hu, bu⟩ := (ht u).mpr (.inl rfl)
  obtain ⟨hv, bv⟩ := (ht v).mpr (.inr rfl)
  have xu : x ≠ u := fun e => sep u (e ▸ ax) bu
  have xv : x ≠ v := fun e => sep v (e ▸ ax) bv
  have yu : y ≠ u := fun e => sep u (e ▸ ay) bu
  have yv : y ≠ v := fun e => sep v (e ▸ ay) bv
  unfold Patch.onFace at hx hy hu hv
  grind

end Kagome.Disk
