import Kagome.Color.State

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}

/-- Unit-load tiles of one fixed routing. Only elementary hexagons occur
here. These properties will be derived from a disjoint grid routing. -/
structure Tiles (u v : T) (w : Finset (Site T)) where
  ring : Site T → T → Prop
  mark : ∀ {e z}, ring e z → e ∈ w ∧ Touch u v e z
  single : ∀ {e z d}, ring e z → d ∈ w → Touch u v d z → d = e
  occupied : ∀ {e z f d}, ring e z → z ∈ corners u v f → d ∈ w →
    (torus u v).onFace f d → d = e
  exclusive : ∀ {e d z y f}, ring e z → ring d y →
    z ∈ corners u v f → y ∈ corners u v f → z = y

variable (A : Tiles u v w) (p : Paint u v)

def Full (f : Face T) : Prop := ∃ z e, A.ring e z ∧ z ∈ corners u v f

def Colored (p : Paint u v) (A : Tiles u v w) (f : Face T) (a : Hue) : Prop :=
  ∃ z e, A.ring e z ∧ z ∈ corners u v f ∧ p.hue z = a

theorem full_color {f : Face T} (h : Full A f) : ∃ a, Colored p A f a := by
  obtain ⟨z,e,r,c⟩ := h
  exact ⟨_,z,e,r,c,rfl⟩

theorem missing_hue {a b c d : Hue}
    (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) : c = d := by
  revert a b c d
  decide

/-- Adjacent full faces agree, even when the centers lie on opposite
sides of the shared spin. -/
theorem agree {f g : Face T} {a b : Hue} {d : Site T}
    (hf : Colored p A f a) (hg : Colored p A g b)
    (df : (torus u v).onFace f d) (dg : (torus u v).onFace g d) : a = b := by
  obtain ⟨x,e,r,c,rfl⟩ := hf
  obtain ⟨y,l,s,k,rfl⟩ := hg
  by_cases eq : x = y
  · rw [eq]
  have other (z : T) (t : Touch u v d z) : p.hue x ≠ p.hue z ∧ p.hue y ≠ p.hue z := by
    have cf := touch_face u v f d df z t
    have cg := touch_face u v g d dg z t
    constructor
    · intro he
      have h := (rainbow p f (p.hue z)).unique ⟨c,he⟩ ⟨cf,rfl⟩
      exact eq (A.exclusive r s (h.symm ▸ cg) k)
    · intro he
      have h := (rainbow p g (p.hue z)).unique ⟨k,he⟩ ⟨cg,rfl⟩
      exact eq (A.exclusive r s c (h.symm ▸ cf))
  have l₁ := other _ (.inl rfl)
  have l₂ := other _ (.inr rfl)
  exact missing_hue (edge_colors p d) l₁.1 l₂.1 l₁.2 l₂.2

theorem tests {x : T} {a : Hue} (hf : Colored p A (x,false) a) : Pass p w a x := by
  obtain ⟨z,e,r,c,rfl⟩ := hf
  obtain ⟨he,t⟩ := A.mark r
  constructor
  · intro hue
    have eq := (rainbow p (x,false) (p.hue z)).unique
      ⟨show x ∈ corners u v (x,false) by simp [corners],hue⟩ ⟨c,rfl⟩
    subst z
    exact ⟨e,⟨he,t⟩,fun d h => A.single r h.1 h.2⟩
  · intro d hd anchor
    have h := A.occupied r c hd ((anchor_face _ _ _ _).mpr anchor)
    subst d
    exact (has_iff _ _ _).mpr ⟨z,t,rfl⟩

end Kagome.Cover
