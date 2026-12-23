import Kagome.Cover.Eight
import Kagome.Cover.Physical

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable {B : Tracks u v w} {x : T} {l : ℕ} {d : Site T}

noncomputable def starLoad (u v z : T) (f : Face T) : ℝ := if f ∈ around u v z then 1 else 0

noncomputable def stripLoad (S : Finset (Face T)) (f : Face T) : ℝ :=
  if f ∈ S then 3/4 else 0

/-- The two allowed payments on the actual chain. The full payment
takes priority over the eight-face option. -/
def Quota (B : Tracks u v w) (x : T) (l : ℕ) (d : Site T) (g : Face T → ℝ) : Prop :=
  (∃ z, Ring B x l d z ∧ g = starLoad u v z) ∨
  ((¬∃ z, Ring B x l d z) ∧ ∃ a b c e f j, Strip B d a b c e f j ∧
    (band u v a b d f j).card = 8 ∧ g = stripLoad (band u v a b d f j))

structure Flow (B : Tracks u v w) (x : T) (l : ℕ) where
  give : Site T → Face T → ℝ
  valid : ∀ d ∈ w, Within u v x l (up d) → Quota B x l d (give d)
  off : ∀ d, ¬ Within u v x l (up d) → ∀ f, give d f = 0

def Margin (B : Tracks u v w) (x : T) (l : ℕ) :=
  ∀ d ∈ w, Within u v x l (up d) → Deep B d

theorem flow_exists (p : Paint u v) (sys : SystoleAtLeast u v 4)
    (room : Margin B x l) : Nonempty (Flow B x l) := by
  classical
  have ex (d : Site T) : ∃ g : Face T → ℝ,
      (d ∈ w → Within u v x l (up d) → Quota B x l d g) ∧
      (¬ Within u v x l (up d) → ∀ f, g f = 0) := by
    by_cases paid : d ∈ w ∧ Within u v x l (up d)
    · rcases eight_or_ring sys p paid.1 paid.2 (room d paid.1 paid.2)
        with ⟨z,h⟩ | ⟨a,b,c,e,f,j,s,t⟩
      · exact ⟨_,fun _ _ => .inl ⟨z,h,rfl⟩,fun bad => (bad paid.2).elim⟩
      by_cases short : ∃ z, Ring B x l d z
      · obtain ⟨z,h⟩ := short
        exact ⟨_,fun _ _ => .inl ⟨z,h,rfl⟩,fun bad => (bad paid.2).elim⟩
      exact ⟨_,fun _ _ => .inr ⟨short,a,b,c,e,f,j,s,t,rfl⟩,fun bad => (bad paid.2).elim⟩
    · exact ⟨fun _ => 0,fun hd t => (paid ⟨hd,t⟩).elim,fun _ _ => rfl⟩
  choose g hg using ex
  exact ⟨⟨g,fun e => (hg e).1,fun e => (hg e).2⟩⟩

variable (p : Paint u v) (Q : Flow B x l)

include p in
theorem Flow.star {z : T} (r : Ring B x l d z) : Q.give d = starLoad u v z := by
  rcases Q.valid d r.occ r.near with ⟨y,k,h⟩|⟨no,_⟩
  · rw [h,Ring.center_unique p k r]
  · exact (no ⟨z,r⟩).elim

theorem Flow.nonneg (occ : d ∈ w) (f : Face T) : 0 ≤ Q.give d f := by
  by_cases near : Within u v x l (up d)
  · rcases Q.valid d occ near with ⟨z,_,eq⟩ | ⟨_,a,b,c,e,i,j,_,_,eq⟩
    · rw [eq,starLoad]; split <;> norm_num
    · rw [eq,stripLoad]; split <;> norm_num
  · rw [Q.off d near]

theorem Flow.support (room : Margin B x l) (occ : d ∈ w) {f : Face T} (nz : Q.give d f ≠ 0) :
    B.domain f ∧ (torus u v).visits (B.uses d) f ∧ Within u v (up d) 4 f.1 := by
  have near : Within u v x l (up d) := Classical.byContradiction fun h => nz (Q.off d h f)
  rcases Q.valid d occ near with ⟨z,r,eq⟩ | ⟨_,a,b,c,e,i,j,s,_,eq⟩
  · rw [eq,starLoad] at nz
    have c := (mem_around _ _ _ _).mp (Classical.byContradiction fun h => nz (if_neg h))
    exact ⟨r.interior _ c,r.visits c,((sender_close c r.center).symm).mono (by decide)⟩
  · rw [eq,stripLoad] at nz
    have h := Strip.reach s f (Classical.byContradiction fun h => nz (if_neg h))
    exact ⟨room d occ near f h.2,h⟩

variable [Fintype T]

include p in
theorem star_total (z : T) : ∑ f, starLoad u v z f = 6 := by
  simp [starLoad,around_size p]

include p in
theorem Flow.six (occ : d ∈ w) (near : Within u v x l (up d)) :
    ∑ f, Q.give d f = 6 := by
  rcases Q.valid d occ near with ⟨z,_,eq⟩ | ⟨_,a,b,c,e,i,j,_,size,eq⟩
  · rw [eq,star_total p]
  · rw [eq]
    norm_num [stripLoad,size]

end Kagome.Cover
