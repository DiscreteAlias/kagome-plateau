import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
Polarization by finite subset sums. Start with an equality on the diagonal,
expand both sides on each subset of an indexed family, and isolate the terms
using every index. For an endomap of a finite set this means a permutation.
Indices, not distinct vector values, are counted.
-/

set_option autoImplicit false

namespace Kagome.Disk

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

def mapsInto (s : Finset I) : Finset (I → I) :=
  Fintype.piFinset (fun _ : I => s)

def used (r : I → I) : Finset I := univ.image r

theorem used_subset (r : I → I) (s : Finset I) :
    used r ⊆ s ↔ r ∈ mapsInto s := by
  rw [mapsInto, Fintype.mem_piFinset]
  constructor
  · exact fun h i => h (mem_image_of_mem r (mem_univ i))
  · intro h j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact h i

/-- Vanishing sums over all maps into each subset imply vanishing of the
sums with each *exact* image. This removes every repeated-index term. -/
theorem exactImageZero (a : (I → I) → ℂ)
    (h : ∀ s, ∑ r ∈ mapsInto s, a r = 0) (s : Finset I) :
    ∑ r : I → I with used r = s, a r = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hfilter : univ.filter (fun r : I → I => used r ∈ s.powerset) = mapsInto s := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_powerset, used_subset]
    have t := Finset.sum_fiberwise_eq_sum_filter univ s.powerset used a
    rw [hfilter, h s, Finset.sum_eq_single s] at t
    · exact t
    · exact fun b hb hne => ih b (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hb, hne⟩)
    · exact fun hbad => False.elim (hbad (mem_powerset.mpr (Subset.refl _)))

theorem permutationZero (a : (I → I) → ℂ)
    (h : ∀ s, ∑ r ∈ mapsInto s, a r = 0) :
    ∑ σ : Equiv.Perm I, a σ = 0 := by
  apply Eq.trans _ (exactImageZero a h univ)
  refine Finset.sum_bij (fun σ _ => (σ : I → I)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    apply mem_filter.mpr
    refine ⟨mem_univ _, eq_univ_of_forall fun j => ?_⟩
    exact mem_image.mpr ⟨σ.symm j, mem_univ _, σ.apply_symm_apply j⟩
  · exact fun _ _ _ _ hfg => Equiv.ext (congrFun hfg)
  · intro r hr
    have surj : Function.Surjective r := by
      intro j
      have hj : j ∈ used r := (mem_filter.mp hr).2.symm ▸ mem_univ j
      obtain ⟨i, _, hi⟩ := mem_image.mp hj
      exact ⟨i, hi⟩
    have bij := (Fintype.bijective_iff_surjective_and_card r).mpr ⟨surj, rfl⟩
    exact ⟨Equiv.ofBijective r bij, mem_univ _, rfl⟩

variable {X J : Type*} [AddCommMonoid X] [Module ℂ X] [Fintype J]

/-- Exact factorial normalization over ℂ. Diagonal equality is needed only
at the subset sums of x. In particular all evaluations may stay inside a
zero-sum subspace. m t i j is the value of factor i in term t on x j. -/
theorem polarize (B : MultilinearMap ℂ (fun _ : I => X) ℂ) (x : I → X)
    (symm : ∀ σ : Equiv.Perm I, B (fun i => x (σ i)) = B x)
    (c : J → ℂ) (m : J → I → I → ℂ)
    (diag : ∀ s : Finset I, B (fun _ => ∑ j ∈ s, x j) =
      ∑ t, c t * ∏ i, ∑ j ∈ s, m t i j) :
    ((Fintype.card I).factorial : ℂ) * B x =
      ∑ t, c t * ∑ σ : Equiv.Perm I, ∏ i, m t i (σ i) := by
  let a := fun r : I → I => B (fun i => x (r i)) - ∑ t, c t * ∏ i, m t i (r i)
  have h (s : Finset I) : ∑ r ∈ mapsInto s, a r = 0 := by
    have eq := diag s
    rw [B.map_sum_finset (α := fun _ => I) (fun _ j => x j) (fun _ => s)] at eq
    simp_rw [Finset.prod_univ_sum (κ := fun _ => I) (fun _ => s), Finset.mul_sum] at eq
    simp only [a, mapsInto, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Fintype.piFinset (fun _ : I => s)) (t := univ)]
    exact sub_eq_zero.mpr eq
  have v := permutationZero a h
  simp only [a, Finset.sum_sub_distrib, symm, Finset.sum_const,
    card_univ, Fintype.card_perm, nsmul_eq_mul] at v
  rw [Finset.sum_comm, sub_eq_zero] at v
  simpa only [Finset.mul_sum] using v

/-- A nonzero diagonal expansion forces a term and a bijection along which
every selected entry is nonzero. No independence of products is needed. -/
theorem selectPermutation (B : MultilinearMap ℂ (fun _ : I => X) ℂ) (x : I → X)
    (symm : ∀ σ : Equiv.Perm I, B (fun i => x (σ i)) = B x)
    (c : J → ℂ) (m : J → I → I → ℂ)
    (diag : ∀ s : Finset I, B (fun _ => ∑ j ∈ s, x j) =
      ∑ t, c t * ∏ i, ∑ j ∈ s, m t i j)
    (hne : B x ≠ 0) :
    ∃ t, c t ≠ 0 ∧ ∃ σ : Equiv.Perm I, ∀ i, m t i (σ i) ≠ 0 := by
  have fact : ((Fintype.card I).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have nz := mul_ne_zero fact hne
  rw [polarize B x symm c m diag] at nz
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨hc, hs⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact ⟨t, hc, σ, fun i => (Finset.prod_ne_zero_iff.mp hσ) i (mem_univ _)⟩

end Kagome.Disk
