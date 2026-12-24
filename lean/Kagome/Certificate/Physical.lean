import Kagome.Certificate.Semantics
import Kagome.Variational.Integer

/-! Reindex the original D, T and P from the physical proof. The only
assumptions are the site ordering and five particles at every live leaf.
The graph and the particular coefficients play no role here. -/
set_option autoImplicit false
namespace Kagome.Local29
open Finset Variational

abbrev Site := Plateau.Spins Plane

structure Layout (xs : List Site) (t : Tree) : Prop where
  unique : xs.Nodup
  sites : xs.toFinset = patch29
  sector : five t 0 = true

variable {xs : List Site} {t : Tree} {w : Word} {i j : Site}

theorem Layout.coeff (ok : Layout xs t) (sub : w ⊆ patch29) :
    coeff5 (read xs t) w = read xs t w := by
  by_cases h : read xs t w = 0
  · simp [coeff5,h]
  have n : w.card = 5 := by
    simpa using read_weight ok.unique ok.sector (show w ⊆ xs.toFinset by rw [ok.sites]; exact sub) h
  simp [coeff5,sub,n]

theorem Layout.norm (ok : Layout xs t) :
    intD (read xs t) = score (xs.map (mode ∅ ∅)) t := by
  rw [score,contraction xs ok.unique,ok.sites]
  simp only [union_empty,sdiff_empty]
  have s : patch29.powersetCard 5 ⊆ patch29.powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  rw [← sum_subset s]
  · apply sum_congr rfl
    intro w m
    rw [ok.coeff (mem_powersetCard.mp m).1]
  · intro w m b
    have sub := mem_powerset.mp m
    have bad : w.card ≠ 5 := fun e => b (mem_powersetCard.mpr ⟨sub,e⟩)
    rw [← ok.coeff sub]
    simp [coeff5,bad]

theorem no_hop (c : Coeff) (out : i ∉ patch29) (w : Word) : removed c i w = 0 := by
  have notSub : ¬ insert i w ⊆ patch29 := fun h => out (h (mem_insert_self _ _))
  simp [removed,coeff5,notSub]

theorem no_pair (c : Coeff) (out : i ∉ patch29) (sub : w ⊆ patch29) : occupied c i w = 0 :=
  if_neg fun m => out (sub m)

theorem outward (c : Coeff) (out : i ∉ patch29 ∨ j ∉ patch29) :
    swapSum c i j = 0 ∧ pairSum c i j = 0 := by
  constructor
  · apply sum_eq_zero
    intro w _
    rcases out with a|a <;> simp [no_hop c a]
  · apply sum_eq_zero
    intro w m
    rcases out with a|a <;> simp [no_pair c a (mem_powersetCard.mp m).1]

theorem all_hops (c : Coeff) (i j : Site) :
    swapSum c i j = ∑ w ∈ patch29.powerset, removed c i w * removed c j w := by
  apply sum_subset (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
  intro w m b
  have bad : w.card ≠ 4 := fun e => b (mem_powersetCard.mpr ⟨mem_powerset.mp m,e⟩)
  by_cases h : i ∈ w
  · simp [removed,h]
  have z : removed c i w = 0 := by simp [removed,h,coeff5,bad]
  rw [z,zero_mul]

theorem Layout.hop (ok : Layout xs t) (a : i ∈ patch29) (b : j ∈ patch29) :
    swapSum (read xs t) i j = score (xs.map (mode {i} {j})) t := by
  rw [all_hops,score,contraction xs ok.unique,ok.sites]
  let M : Word := {i} ∪ {j}
  have s : (patch29 \ M).powerset ⊆ patch29.powerset := by
    intro w m
    exact mem_powerset.mpr ((mem_powerset.mp m).trans sdiff_subset)
  rw [← sum_subset s]
  · apply sum_congr rfl
    intro w m
    have sub : w ⊆ patch29 := mem_powerset.mp (s m)
    have l : i ∉ w := fun e => (mem_sdiff.mp (mem_powerset.mp m e)).2 (by simp [M])
    have r : j ∉ w := fun e => (mem_sdiff.mp (mem_powerset.mp m e)).2 (by simp [M])
    simp only [union_singleton,removed,if_neg l,if_neg r,ok.coeff (insert_subset a sub),
      ok.coeff (insert_subset b sub)]
  · intro w m out
    by_cases l : i ∈ w
    · simp [removed,l]
    by_cases r : j ∈ w
    · simp [removed,r]
    apply False.elim
    apply out
    apply mem_powerset.mpr
    intro x e
    refine mem_sdiff.mpr ⟨mem_powerset.mp m e,?_⟩
    simp only [M,mem_union,mem_singleton]
    rintro (rfl|rfl) <;> contradiction

theorem all_pairs (c : Coeff) (i j : Site) :
    pairSum c i j = ∑ w ∈ patch29.powerset, occupied c i w * occupied c j w := by
  apply sum_subset (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
  intro w m b
  have bad : w.card ≠ 5 := fun e => b (mem_powersetCard.mpr ⟨mem_powerset.mp m,e⟩)
  simp [occupied,coeff5,bad]

theorem Layout.pair (ok : Layout xs t) (a : i ∈ patch29) (b : j ∈ patch29) :
    pairSum (read xs t) i j = score (xs.map (mode {i,j} {i,j})) t := by
  let M : Word := {i,j}
  have sub : M ⊆ patch29 := insert_subset a (singleton_subset_iff.mpr b)
  rw [all_pairs,score,contraction xs ok.unique,ok.sites,union_idempotent]
  trans ∑ w ∈ patch29.powerset.filter (M ⊆ ·), read xs t w * read xs t w
  · rw [sum_filter]
    apply sum_congr rfl
    intro w m
    rw [occupied,occupied,ok.coeff (mem_powerset.mp m)]
    by_cases l : i ∈ w <;> by_cases r : j ∈ w <;>
      simp [M,insert_subset_iff,l,r]
  · symm
    refine sum_bij' (fun w _ => w ∪ M) (fun w _ => w \ M) ?_ ?_ ?_ ?_ ?_
    · intro w m
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset ((mem_powerset.mp m).trans sdiff_subset)
        sub),subset_union_right⟩
    · intro w m
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp m).1) (Subset.refl M))
    · intro w m
      ext x
      have imp : x ∈ w → x ∉ M := fun e => (mem_sdiff.mp (mem_powerset.mp m e)).2
      simp only [mem_sdiff,mem_union]
      tauto
    · intro w m
      exact sdiff_union_of_subset (mem_filter.mp m).2
    · intro _ _
      rfl

end Kagome.Local29
