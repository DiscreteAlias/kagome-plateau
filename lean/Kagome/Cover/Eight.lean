import Kagome.Cover.Strip

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable {B : Tracks u v w} {a b c d e f g : Site T}
  (sys : SystoleAtLeast u v 4)

omit [DecidableEq T] in
include sys in
theorem separated (ne : a ≠ b) (x : up a = up b) (y : down u v a = down u v b) :
    False :=
  ne (pair_unique (by decide : 0 < 1) (by decide : 0 < 1) (fits_of_systole sys (by decide))
    _ _ x y)

omit [DecidableEq T] in
include sys in
theorem down_open (_ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d)
    (x : up a = up b) (y : down u v b = down u v c) (z : up c = up d) :
    down u v a ≠ down u v d := by
  intro h
  have ne : d ≠ a := by
    intro eq
    subst d
    exact separated sys bc (x.symm.trans z.symm) y
  exact four_open sys bc cd ne y z h.symm x.symm

variable (p : Paint u v) (h : Strip B d a b c e f g)
  {x : T} {l : ℕ} (occ : d ∈ w) (near : Within u v x l (up d))
  (deep : Deep B d) (long : ¬∃ z, Ring B x l d z)

include sys p h occ near deep long in
theorem Strip.up_end : up a ≠ up f := by
  intro eq
  obtain ⟨ab,bc,cd,de,ef,_⟩ := h.turn
  obtain ⟨z,corn⟩ := six_closed sys ab bc cd de ef h.ab h.bc h.cd h.de h.ef eq.symm
  apply long
  refine ⟨z,seal_ring p occ near deep ((corn d).mpr (by tauto)) ?_⟩
  intro i ti
  obtain ⟨ha,hb,hc,hd,he,hf,_⟩ := h.used
  rcases (corn i).mp ti with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

include sys p h occ near deep long in
theorem Strip.down_end : down u v a ≠ down u v g := by
  intro eq
  obtain ⟨_,bc,cd,de,ef,fg⟩ := h.turn
  have gb : g ≠ b := by
    intro k
    exact four_open sys cd de ef h.cd h.de h.ef
      (h.bc.symm.trans ((congrArg up k.symm).trans h.fg.symm))
  obtain ⟨z,corn⟩ := six_closed sys cd de ef fg gb h.cd h.de h.ef h.fg
    (eq.symm.trans h.ab) h.bc
  apply long
  refine ⟨z,seal_ring p occ near deep ((corn d).mpr (by tauto)) ?_⟩
  intro i ti
  obtain ⟨_,hb,hc,hd,he,hf,hg⟩ := h.used
  rcases (corn i).mp ti with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

include sys p h occ near deep long in
theorem Strip.eight : (band u v a b d f g).card = 8 := by
  have uaf := Strip.up_end sys p h occ near deep long
  have dag := Strip.down_end sys p h occ near deep long
  obtain ⟨ab,bc,cd,de,ef,fg⟩ := h.turn
  have uab : up a ≠ up b := fun eq => separated sys ab eq h.ab
  have ubd : up b ≠ up d := fun eq => separated sys cd (h.bc.symm.trans eq) h.cd
  have udf : up d ≠ up f := fun eq => separated sys ef (h.de.symm.trans eq) h.ef
  have uad := four_open sys ab bc cd h.ab h.bc h.cd
  have ubf : up b ≠ up f := h.bc.symm ▸ four_open sys cd de ef h.cd h.de h.ef
  have dad : down u v a ≠ down u v d :=
    fun eq => separated sys bc h.bc (h.ab.symm.trans (eq.trans h.cd.symm))
  have ddf : down u v d ≠ down u v f :=
    fun eq => separated sys de h.de (eq.trans h.ef.symm)
  have dfg : down u v f ≠ down u v g := fun eq => separated sys fg h.fg eq
  have daf : down u v a ≠ down u v f := by
    rw [h.ab,← h.ef]
    exact down_open sys bc cd de h.bc h.cd h.de
  have ddg := down_open sys de ef fg h.de h.ef h.fg
  simp [band,uab,uad,uaf,ubd,ubf,udf,dad,daf,dag,ddf,ddg,dfg]

include sys p occ near deep in
theorem eight_or_ring :
    (∃ z, Ring B x l d z) ∨
    ∃ a b c e f g, Strip B d a b c e f g ∧ (band u v a b d f g).card = 8 := by
  by_cases short : ∃ z, Ring B x l d z
  · exact .inl short
  obtain ⟨a,b,c,e,f,g,h⟩ := strip_exists occ deep
  exact .inr ⟨a,b,c,e,f,g,h,Strip.eight sys p h occ near deep short⟩

end Kagome.Cover
