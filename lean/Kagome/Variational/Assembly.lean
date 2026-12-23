import Kagome.Variational.Add

/-! The witness is a product of *states*, not a product of individual
magnons. Each factor has arbitrary internal correlations. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset
open Plateau (Spins form)

variable {E ι : Type} [DecidableEq E]

theorem vacuum_on : On (∅ : Finset E) (ket ∅) := by
  intro w h
  by_cases z : w = ∅
  · rw [z]
  · exact False.elim (h (if_neg z))

theorem vacuum_sector : Sector 0 (ket (∅ : Finset E)) := by
  intro w h
  exact if_neg (fun eq => h (by rw [eq,card_empty]))

variable {T : Type} [AddCommGroup T] {u v : T} {X : Finset (Spins T)}
  {U : ι → Finset (Spins T)} {I : Finset ι}

theorem Apart.union [DecidableEq T] (d : ∀ i ∈ I, Apart u v X (U i)) :
    Apart u v X (I.biUnion U) := by
  intro f x y a b hx hy
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp hy
  exact d i hi f x y a b hx m

variable [DecidableEq T] [Fintype T] (Δ : ℝ)

theorem vacuum_cost (u v : T) (h : ℝ) : cost u v Δ h (ket ∅) = 0 := by
  have d : Apart u v ∅ ∅ := fun _ _ _ _ _ q => False.elim (notMem_empty _ q)
  have e := cost_join Δ h d vacuum_on vacuum_on (ket_mass _) (ket_mass _)
  have j : join ∅ (ket ∅) (ket ∅) = ket (∅ : Finset (Spins T)) := by
    funext w
    simp [join,ket_at]
  rw [j] at e
  exact (add_left_cancel ((add_zero _).trans e)).symm

/-- Every nontrivial amplitude is specified. There is no assumption
about the number of factors, unused sites or shared neighbours. -/
theorem assemble (h : ℝ) (I : Finset ι) (U : ι → Finset (Spins T))
    (p : ι → State (Spins T)) (k : ι → ℕ)
    (apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Apart u v (U i) (U j))
    (onS : ∀ i ∈ I, On (U i) (p i)) (unit : ∀ i ∈ I, mass (p i) = 1)
    (sec : ∀ i ∈ I, Sector (k i) (p i)) :
    ∃ ψ : State (Spins T), On (I.biUnion U) ψ ∧ mass ψ = 1 ∧
      Sector (∑ i ∈ I, k i) ψ ∧ cost u v Δ h ψ = ∑ i ∈ I, cost u v Δ h (p i) ∧
      ∀ w, w ⊆ I.biUnion U → ψ w = ∏ i ∈ I, p i (w ∩ U i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty,sum_empty,prod_empty]
    refine ⟨ket ∅,vacuum_on,ket_mass _,vacuum_sector,vacuum_cost _ _ _ _,?_⟩
    intro w m
    rw [subset_empty.mp m,ket_at]
  | @insert i I out ih =>
    have m := mem_insert_self i I
    have sub := subset_insert i I
    have d : Apart u v (U i) (I.biUnion U) := by
      apply Apart.union
      intro j hj
      exact apart i m j (sub hj) (fun e => out (e ▸ hj))
    obtain ⟨r,b,n,s,c,amp⟩ := ih
      (fun j hj l hl => apart j (sub hj) l (sub hl))
      (fun j hj => onS j (sub hj)) (fun j hj => unit j (sub hj)) (fun j hj => sec j (sub hj))
    rw [biUnion_insert,sum_insert out,sum_insert out]
    refine ⟨join (U i) (p i) r,join_on (onS i m) b,?_,join_sector (sec i m) s _,?_,?_⟩
    · rw [mass_join d.disjoint (onS i m) b,unit i m,n,one_mul]
    · rw [cost_join Δ h d (onS i m) b (unit i m) n,c]
    · intro w hw
      have subw : w \ U i ⊆ I.biUnion U := by
        intro x hx
        obtain ⟨a1,a2⟩ := mem_sdiff.mp hx
        exact (mem_union.mp (hw a1)).resolve_left a2
      rw [join,amp _ subw,prod_insert out]
      congr 1
      apply prod_congr rfl
      intro j hj
      have e : (w \ U i) ∩ U j = w ∩ U j := by
        ext x
        simp only [mem_inter,mem_sdiff]
        have nd : x ∈ U j → x ∉ U i := fun l t =>
          disjoint_left.mp d.disjoint t (mem_biUnion.mpr ⟨j,hj,l⟩)
        tauto
      rw [e]

end Kagome.Variational
