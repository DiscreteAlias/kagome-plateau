import Kagome.Cover.Bill

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

open Kagome.Color.Bulk Kagome.Guide
variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable [Fintype T] {B : Tracks u v w} {x : T}
  (p : Paint u v) (Q : Flow B x cutoff)

noncomputable def shell (B : Tracks u v w) (x : T) (i : ℕ) :=
  crop u v x (edge (i+1)) (holes (tiles p B x cutoff)) \
    crop u v x (edge i) (holes (tiles p B x cutoff))

theorem collar_bounds {i : ℕ} (hi : i < shellCount) :
    4 ≤ middle i ∧ middle i ≤ cutoff ∧ edge i + tau ≤ middle i-4 ∧
    middle i+2+tau ≤ edge (i+1) ∧ middle i+2 ≤ outer ∧
    middle i+2+(radius+4)+tau ≤ 3*radius := by
  unfold shellCount at hi
  unfold middle edge cutoff outer radius tau
  omega

theorem collision {i : ℕ} (hi : i < shellCount) (seed : Seed p w x)
    {e : Site T} (occ : e ∈ w) (pos : 0 < bill p Q (middle i) e)
    (clear : Solid (tiles p B x cutoff) (up e) tau) :
    up e ∈ ambiguities p w tau radius ∩ ball u v x outer := by
  have bounds := (collar_bounds hi).2.2.2.2
  have near := bill_near p Q occ pos
  obtain ⟨a,pass,forced⟩ := rigidity p _ clear
  obtain ⟨z,r,eq⟩ := forced e occ (.here _)
  change Ring B x cutoff e z at r
  have ne : a ≠ chosen p w (up e) := by
    intro same
    have identical : delivery p w e = z := assign_forced p _ r.center (eq.trans same)
    rw [bill,identical,Flow.star p Q r,sub_self] at pos
    exact (lt_irrefl _ pos)
  have own := (chosen_pass p w (up e) tau).mpr (fun bad => bad ⟨a,pass⟩)
  obtain ⟨f,hf,fail⟩ := seed
  have far := (fail.shift (near.symm.append hf)).mono bounds.2
  refine mem_inter.mpr ⟨?_,(mem_ball _ _ _ _ _).mpr (near.mono bounds.1)⟩
  exact (mem_marked _ _).mpr ⟨far,a,_,ne,pass.shrink (by decide),own.shrink (by decide)⟩

theorem charge (room : Margin B x cutoff) {i : ℕ} (hi : i < shellCount)
    (seed : Seed p w x) {e : Site T} (occ : e ∈ w) (pos : 0 < bill p Q (middle i) e) :
    up e ∈ ambiguities p w tau radius ∩ ball u v x outer ∨
    ∃ f ∈ shell p B x i, Within u v (up e) tau f.1 := by
  by_cases clear : Solid (tiles p B x cutoff) (up e) tau
  · exact .inl (collision p Q hi seed occ pos clear)
  unfold Solid at clear
  push Not at clear
  obtain ⟨z,d,b,h⟩ := clear
  obtain ⟨h4,hl,small,big,_⟩ := collar_bounds hi
  refine .inr ⟨(z,b),mem_sdiff.mpr ⟨?_,?_⟩,d⟩
  · exact (in_crop _ _ _ _).mpr ⟨(is_hole _ _).mpr h,
      ((bill_near p Q occ pos).append d).mono big⟩
  · intro k
    have innerZ := ((in_crop _ _ _ _).mp k).2
    exact bill_far p Q room h4 hl occ pos ((innerZ.append d.symm).mono small)

end Kagome.Cover
