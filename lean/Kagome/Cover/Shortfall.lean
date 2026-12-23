import Kagome.Cover.Loads

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable {B : Tracks u v w} {x : T} {l : ℕ} {d : Site T} (p : Paint u v)
  (Q : Flow B x l) (room : Margin B x l)

noncomputable def received (f : Face T) := ∑ e ∈ w, Q.give e f

include room in
theorem Flow.only {f : Face T} (he : d ∈ w) (nz : Q.give d f ≠ 0) :
    received Q f = Q.give d f := by
  apply sum_eq_single_of_mem d he
  intro e h ne
  by_contra bad
  obtain ⟨dom,⟨i,hi,u'⟩,_⟩ := Q.support room h bad
  obtain ⟨_,⟨j,hj,v'⟩,_⟩ := Q.support room he nz
  exact ne (B.unique dom hi hj u' v')

include room in
theorem full_amount (f : Face T) (h : Full (tiles p B x l) f) : received Q f = 1 := by
  obtain ⟨z,d,r,c⟩ := h
  change Ring B x l d z at r
  have g : Q.give d f = 1 := by
    rw [Flow.star p Q r,starLoad,if_pos ((mem_around _ _ _ _).mpr c)]
  exact (Q.only room r.occ (g.symm ▸ one_ne_zero : Q.give d f ≠ 0)).trans g

include room in
theorem partial_amount (f : Face T) (h : ¬Full (tiles p B x l) f) :
    received Q f = 0 ∨ received Q f = 3/4 := by
  by_cases z : ∀ d ∈ w, Q.give d f = 0
  · exact .inl (sum_eq_zero z)
  push Not at z
  obtain ⟨d,hd,nz⟩ := z
  have near : Within u v x l (up d) := Classical.byContradiction fun g => nz (Q.off d g f)
  rw [Q.only room hd nz]
  rcases Q.valid d hd near with ⟨y,r,eq⟩|⟨_,a,b,c,e,i,j,_,_,eq⟩
  · rw [eq,starLoad] at nz
    have m := (mem_around _ _ _ _).mp (Classical.byContradiction fun k => nz (if_neg k))
    exact (h ⟨y,d,r,m⟩).elim
  · rw [eq,stripLoad]
    split <;> simp

include p room in
theorem face_bound (f : Face T) :
    received Q f = 0 ∨ received Q f = 3/4 ∨ received Q f = 1 := by
  by_cases ok : Full (tiles p B x l) f
  · exact .inr (.inr (full_amount p Q room _ ok))
  rcases partial_amount p Q room f ok with a|a
  · exact .inl a
  · exact .inr (.inl a)

variable [Fintype T]

include room in
theorem hole_exact (f : Face T) :
    f ∈ holes (tiles p B x l) ↔ received Q f < 1 := by
  rw [is_hole]
  constructor
  · intro missing
    rcases partial_amount p Q room f missing with h|h <;> rw [h] <;> norm_num
  · intro h full
    rw [full_amount p Q room _ full] at h
    exact lt_irrefl _ h

include room in
theorem shortfall (S : Finset (Face T)) :
    (((holes (tiles p B x l) ∩ S).card : ℝ) / 4) ≤ ∑ f ∈ S, (1 - received Q f) := by
  have each (f : Face T) :
      (if f ∈ holes (tiles p B x l) then (1:ℝ)/4 else 0) ≤ 1 - received Q f := by
    simp only [hole_exact p Q room]
    rcases face_bound p Q room f with h|h|h <;> rw [h] <;> norm_num
  have s := sum_le_sum (s := S) (fun f _ => each f)
  simpa [filter_mem_eq_inter,inter_comm,div_eq_mul_inv] using s

end Kagome.Cover
