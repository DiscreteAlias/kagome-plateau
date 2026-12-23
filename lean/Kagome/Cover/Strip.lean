import Kagome.Cover.Hex
import Kagome.Cover.Closure

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

variable {T : Type} [AddCommGroup T] {u v : T} {w : Finset (Site T)} {B : Tracks u v w}
  {a b c d e f g : Site T}

/-- The seven crossed spins between eight consecutive faces. The
distinguished crossing d is between the fourth and fifth face. -/
structure Strip (B : Tracks u v w) (d a b c e f g : Site T) : Prop where
  used : B.uses d a ∧ B.uses d b ∧ B.uses d c ∧ B.uses d d ∧
    B.uses d e ∧ B.uses d f ∧ B.uses d g
  turn : a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ e ≠ f ∧ f ≠ g
  ab : down u v a = down u v b
  bc : up b = up c
  cd : down u v c = down u v d
  de : up d = up e
  ef : down u v e = down u v f
  fg : up f = up g

theorem strip_exists (occ : d ∈ w) (deep : Deep B d) :
    ∃ a b c e f g, Strip B d a b c e f g := by
  have t := deep (up d,false) (.here _)
  have start := B.start occ t ((incidents _ _ _ _).mpr (.inl rfl))
  obtain ⟨e,de,he,E⟩ := next_up start t
  have g₁ : Within u v (up d) 1 (down u v e) := E.symm ▸ anchor_dist e
  obtain ⟨f,ef,hf,F⟩ := next_down he (deep _ (g₁.mono (by decide)))
  have g₂ : Within u v (up d) 2 (up f) := g₁.append (F.symm ▸ (anchor_dist f).symm)
  obtain ⟨g,fg,hg,G⟩ := next_up hf (deep _ (g₂.mono (by decide)))
  have h₁ := anchor_dist (u := u) (v := v) d
  obtain ⟨c,dc,hc,C⟩ := next_down start (deep _ (h₁.mono (by decide)))
  have h₂ : Within u v (up d) 2 (up c) := h₁.append (C.symm ▸ (anchor_dist c).symm)
  obtain ⟨b,cb,hb,Y⟩ := next_up hc (deep _ (h₂.mono (by decide)))
  have h₃ : Within u v (up d) 3 (down u v b) := h₂.append (Y.symm ▸ anchor_dist b)
  obtain ⟨a,ba,ha,X⟩ := next_down hb (deep _ (h₃.mono (by decide)))
  exact ⟨a,b,c,e,f,g,⟨ha,hb,hc,start,he,hf,hg⟩,⟨ba.symm,cb.symm,dc.symm,de,ef,fg⟩,
    X.symm,Y.symm,C.symm,E,F,G⟩

variable [DecidableEq T]

def band (u v : T) (a b d f g : Site T) : Finset (Face T) :=
  {(up a,false),(down u v a,true),(up b,false),(down u v d,true),
    (up d,false),(down u v f,true),(up f,false),(down u v g,true)}

variable (h : Strip B d a b c e f g)

include h in
theorem Strip.reach (z : Face T) (hz : z ∈ band u v a b d f g) :
    (torus u v).visits (B.uses d) z ∧ Within u v (up d) 4 z.1 := by
  obtain ⟨ha,hb,_,hd,_,hf,hg⟩ := h.used
  have t₁ := anchor_dist (u := u) (v := v) d
  have t₂ : Within u v (up d) 2 (up b) := by
    rw [h.bc]; exact t₁.append (h.cd ▸ (anchor_dist c).symm)
  have t₃ : Within u v (up d) 3 (down u v a) := by rw [h.ab]; exact t₂.append (anchor_dist b)
  have s₁ : Within u v (up d) 1 (down u v f) := by rw [h.de,← h.ef]; exact anchor_dist e
  have s₂ := s₁.append (anchor_dist f).symm
  have s₃ : Within u v (up d) 3 (down u v g) := s₂.append (h.fg.symm ▸ anchor_dist g)
  simp only [band,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨a,(incidents _ _ _ _).mpr (.inl rfl),ha⟩,t₃.append (anchor_dist a).symm⟩
  · exact ⟨⟨a,(incidents _ _ _ _).mpr (.inr rfl),ha⟩,t₃.mono (by decide)⟩
  · exact ⟨⟨b,(incidents _ _ _ _).mpr (.inl rfl),hb⟩,t₂.mono (by decide)⟩
  · exact ⟨⟨d,(incidents _ _ _ _).mpr (.inr rfl),hd⟩,t₁.mono (by decide)⟩
  · exact ⟨⟨d,(incidents _ _ _ _).mpr (.inl rfl),hd⟩,.here _⟩
  · exact ⟨⟨f,(incidents _ _ _ _).mpr (.inr rfl),hf⟩,s₁.mono (by decide)⟩
  · exact ⟨⟨f,(incidents _ _ _ _).mpr (.inl rfl),hf⟩,s₂.mono (by decide)⟩
  · exact ⟨⟨g,(incidents _ _ _ _).mpr (.inr rfl),hg⟩,s₃.mono (by decide)⟩

end Kagome.Cover
