import Kagome.Cover.Tracks

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}

theorem pair_subset {E : Type} {P Q : E → Prop}
    (a : Two P) (b : Two Q) (h : ∀ d, P d → Q d) (e : E) (he : Q e) : P e := by
  obtain ⟨i,j,ne,s⟩ := a
  obtain ⟨x,y,_,t⟩ := b
  have p := (t i).mp (h i ((s i).mpr (.inl rfl)))
  have q := (t j).mp (h j ((s j).mpr (.inr rfl)))
  rw [s]
  have r := (t e).mp he
  grind

variable (p : Paint u v) {B : Tracks u v w} {x z : T} {l : ℕ} {d i j : Site T}

include p in
theorem star_pair (f : Face T) (t : Touch u v i z) (onF : (torus u v).onFace f i) :
    Two (fun e => (torus u v).onFace f e ∧ Touch u v e z) := by
  let a := fun y => decide (z = y)
  have same : (torus u v).cross a = fun e => Touch u v e z := by
    funext e
    apply propext
    have ne : (torus u v).src e ≠ (torus u v).dst e :=
      fun h => edge_colors p e (congrArg p.hue h)
    simp only [Patch.cross, a,Touch]
    by_cases ha : z = (torus u v).src e
    · simp [ha,ne]
    by_cases hb : z = (torus u v).dst e
    · simp [hb,Ne.symm ne]
    simp [ha,hb]
  have h := twoSides (torus u v) a f ⟨i,onF,by rw [same]; exact t⟩
  rw [same] at h
  exact h

include p in
theorem sealed_star (all : ∀ e, Touch u v e z → B.uses d e) (t : Touch u v d z) :
    ∀ e, B.uses d e ↔ Touch u v e z := by
  have localStep {a b f} (dom : B.domain f)
      (af : (torus u v).onFace f a) (bf : (torus u v).onFace f b)
      (ha : B.uses d a) (hb : B.uses d b) (ta : Touch u v a z) : Touch u v b z :=
    (pair_subset (star_pair p f ta af) (B.paired ha dom af)
      (fun e h => ⟨h.1,all e h.2⟩) b ⟨bf,hb⟩).2
  have h := B.linked (fun e => Touch u v e z) t
    (fun dom af bf ha hb => ⟨localStep dom af bf ha hb,localStep dom bf af hb ha⟩)
  exact fun e => ⟨h e,all e⟩

/-- Enough face margin for the eight visited faces and for any star
around an endpoint of the marked edge. -/
def Deep (B : Tracks u v w) (d : Site T) :=
  ∀ f, Within u v (up d) 4 f.1 → B.domain f

include p in
theorem seal_ring (occ : d ∈ w) (near : Within u v x l (up d))
    (deep : Deep B d) (touch : Touch u v d z)
    (all : ∀ e, Touch u v e z → B.uses d e) : Ring B x l d z := by
  refine ⟨occ,near,touch,sealed_star p all touch,?_⟩
  rintro ⟨y,b⟩ c
  exact deep _ ((touch.close.symm.append (corner_close c).symm).mono (by decide))

omit [DecidableEq T] in
theorem next_side {f : Face T} (used : B.uses d i) (dom : B.domain f)
    (onF : (torus u v).onFace f i) : ∃ j, i ≠ j ∧ B.uses d j ∧ (torus u v).onFace f j := by
  obtain ⟨a,b,ne,pair⟩ := B.paired used dom onF
  rcases (pair i).mp ⟨onF,used⟩ with rfl|rfl
  · have h := (pair b).mpr (.inr rfl)
    exact ⟨b,ne,h.2,h.1⟩
  · have h := (pair a).mpr (.inl rfl)
    exact ⟨a,ne.symm,h.2,h.1⟩

omit [DecidableEq T] in
theorem next_up (used : B.uses d i) (dom : B.domain (up i,false)) :
    ∃ j, i ≠ j ∧ B.uses d j ∧ up i = up j := by
  obtain ⟨j,h,u',onF⟩ := next_side used dom ((incidents _ _ _ _).mpr (.inl rfl))
  exact ⟨j,h,u',((anchor_face _ _ _ _).mp onF).symm⟩

omit [DecidableEq T] in
theorem next_down (used : B.uses d i) (dom : B.domain (down u v i,true)) :
    ∃ j, i ≠ j ∧ B.uses d j ∧ down u v i = down u v j := by
  obtain ⟨j,h,u',onF⟩ := next_side used dom ((incidents _ _ _ _).mpr (.inr rfl))
  rw [incidents] at onF
  exact ⟨j,h,u',congrArg Prod.fst (onF.resolve_left (by simp))⟩

end Kagome.Cover
