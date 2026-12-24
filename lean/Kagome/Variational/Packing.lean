import Kagome.Variational.Rings
import Kagome.Variational.Assembly

/-! Combine all five-flip blocks with the untouched part of the crystal.
The only energy input per block is an isolated full-space trial state. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset
open Plateau (Spins Color3 cellsOf)

variable {T : Type} [AddCommGroup T] [DecidableEq T] [Fintype T] {u v : T}
  {Δ ε : ℝ}

theorem Attains.plus {X Y : Finset (Spins T)} {k l : ℕ} {a b : ℝ}
    (p : Attains u v Δ X k a) (r : Attains u v Δ Y l b) (d : Apart u v X Y) :
    Attains u v Δ (X ∪ Y) (k+l) (a+b) := by
  obtain ⟨x,h,n,s,e⟩ := p
  obtain ⟨y,g,m,t,f⟩ := r
  refine ⟨join X x y,join_on h g,?_,join_sector s t _,?_⟩
  · rw [mass_join d.disjoint h g,n,m,mul_one]
  · rw [cost_join _ _ d h g n m,e,f]

theorem many_blocks (I : Finset T)
    (gap : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Apart u v (block u v x) (block u v y))
    (one : ∀ x ∈ I, Attains u v Δ (block u v x) 5 ε) :
    Attains u v Δ (I.biUnion (block u v)) (5*I.card) (I.card*ε) := by
  let p := fun x => if m : x ∈ I then (one x m).choose else 0
  have e (x) (m : x ∈ I) : On (block u v x) (p x) ∧ mass (p x) = 1 ∧
      Sector 5 (p x) ∧ cost u v Δ (1+2*Δ) (p x) = ε := by
    rw [show p x = (one x m).choose from dif_pos m]
    exact (one x m).choose_spec
  obtain ⟨w,a,n,s,c,_⟩ := assemble Δ (1+2*Δ) I (block u v) p (fun _ => 5) gap
    (fun x m => (e x m).1) (fun x m => (e x m).2.1) (fun x m => (e x m).2.2.1)
  refine ⟨w,a,n,?_,?_⟩
  · simpa only [sum_const,smul_eq_mul,mul_comm I.card] using s
  · rw [c,sum_congr rfl (g:=fun _ => ε) (fun x m => (e x m).2.2.2),sum_const,nsmul_eq_mul]

omit [Fintype T] in
theorem blocks_cover (u v : T) (I : Finset T) :
    Covers u v (I.biUnion (centers u v)) (I.biUnion (block u v)) := by
  intro i m f hi
  obtain ⟨x,hx,b⟩ := mem_biUnion.mp m
  obtain ⟨y,hy,c⟩ := block_covers u v x i b f hi
  exact ⟨y,mem_biUnion.mpr ⟨x,hx,hy⟩,c⟩

/-- q+m flips and saturation cost mε. Empty remainder and empty packing
are permitted. Four distinct centers suffice for the counting step. -/
theorem packed (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1)
    (I : Finset T) (mono : ∀ x ∈ I, χ x = 0)
    (dis : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (centers u v x) (centers u v y))
    (four : ∀ x ∈ I, (centers u v x).card = 4)
    (one : ∀ x ∈ I, Attains u v Δ (block u v x) 5 ε) :
    ∃ X, Attains u v Δ X (Fintype.card (Spins T) / 9 + I.card) (I.card*ε) := by
  let A := I.biUnion (centers u v)
  let R := cellsOf χ 0 \ A
  have ma : ∀ y ∈ A, χ y = 0 := by
    intro y hy
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
    rw [centers_color u v x χ hu hv y h,mono x hx]
  have sub : A ⊆ cellsOf χ 0 := fun y hy => mem_filter.mpr ⟨mem_univ _,ma y hy⟩
  have mr : ∀ y ∈ R, χ y = 0 := fun _ hy => (mem_filter.mp (mem_sdiff.mp hy).1).2
  have e : A.card = I.card * 4 := by
    unfold A
    rw [card_biUnion (show I.toSet.PairwiseDisjoint (centers u v) from
      fun x hx y hy d => dis x hx y hy d),
      sum_congr rfl (g:=fun _ => 4) four,sum_const,smul_eq_mul]
  have f : 5*I.card + R.card = Fintype.card (Spins T) / 9 + I.card := by
    have z : R.card + A.card = (cellsOf χ 0).card := card_sdiff_add_card_eq_card sub
    have v9 := Plateau.spin_count u χ hu 0
    omega
  have blocks := many_blocks I (fun x hx y hy ne =>
    blocks_apart u v x y χ hu hv ((mono x hx).trans (mono y hy).symm) (dis x hx y hy ne)) one
  have rest := remaining_rings u v R Δ χ hu hv mr
  have d : Disjoint A R := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have both := blocks.plus rest (separate χ hu hv (blocks_cover u v I) (rings_covers u v R)
    d (fun p hp q hq => (ma p hp).trans (mr q hq).symm))
  rw [f,add_zero] at both
  exact ⟨_,both⟩

end Kagome.Variational
