import Kagome.Span.Spanning

/-! Unit edge lengths. The shortest-walk formulation and the ordinary
pairwise edge-disjointness condition of the manuscript. -/
set_option autoImplicit false
namespace Kagome.Span
open Kagome.Disk Finset

variable {V I : Type}

def unitNet (r : V → V → Prop) : Net V := fun x y k => r x y ∧ k = 1

def DisjointCuts (r : V → V → Prop) (A : I → V → Bool) : Prop :=
  ∀ x y, r x y → ∀ i j, A i x ≠ A i y → A j x ≠ A j y → i = j

variable {r : V → V → Prop} {b : Block V}

theorem fits_iff : Fits (unitNet r) b ↔ DisjointCuts r b.cuts := by
  classical
  constructor
  · intro fit x y e i j ci cj
    by_contra ne
    have le := fit (show unitNet r x y 1 from ⟨e,rfl⟩)
    have low := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => cost (b.cuts k) x y)
      (subset_univ ({i,j} : Finset b.slot)) (fun _ _ _ => Nat.zero_le _)
    have h := low.trans le
    rw [sum_pair ne] at h
    simp [cost,ci,cj] at h
  · rintro dis x y k ⟨e,rfl⟩
    unfold Block.charge
    by_cases any : ∃ i, b.cuts i x ≠ b.cuts i y
    · obtain ⟨i,hi⟩ := any
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [cost,hi]
      · intro j _ ne
        exact if_pos (by by_contra h; exact ne (dis x y e j i h hi))
    · push Not at any
      simp [cost,any]

variable [Fintype I] [Fintype V]

/-- Explicit finite sum with precisely the requested number of cut slots. -/
structure Formula (r : V → V → Prop) (I : Type) [Fintype I] (q : Func V) where
  terms : Type
  finite : Fintype terms
  coeff : terms → ℂ
  cuts : terms → I → V → Bool
  apart : ∀ j, DisjointCuts r (cuts j)
  value : ∀ z, q z = ∑ j, coeff j * ∏ i, cutForm (cuts j i) z

attribute [instance] Formula.finite

theorem explicitSum {q : Func V} (h : Built (unitNet r) (Fintype.card I) q) :
    Nonempty (Formula r I q) := by
  induction h with
  | zero =>
    refine ⟨⟨Empty, inferInstance, fun _ => 0, (fun t => nomatch t), (fun t => nomatch t), ?_⟩⟩
    intro z
    simp
  | term b len fit c =>
    let e : I ≃ b.slot := Fintype.equivOfCardEq len.symm
    refine ⟨⟨Unit, inferInstance, fun _ => c, fun _ i => b.cuts (e i), ?_, ?_⟩⟩
    · exact fun _ x y xy _ _ ci cj => e.injective ((fits_iff.mp fit) x y xy _ _ ci cj)
    · intro z
      simp only [Fintype.sum_unique]
      exact congrArg (c * ·) (Equiv.prod_comp e (fun j => cutForm (b.cuts j) z)).symm
  | add _ _ ih jh =>
    obtain ⟨A⟩ := ih
    obtain ⟨B⟩ := jh
    refine ⟨⟨A.terms ⊕ B.terms, inferInstance, Sum.elim A.coeff B.coeff,
      Sum.elim A.cuts B.cuts, ?_, ?_⟩⟩
    · rintro (j|j)
      · exact A.apart j
      · exact B.apart j
    · intro z
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← A.value, ← B.value]

variable [DecidableEq V]

def Connected (r : V → V → Prop) : Prop := ∀ u v, ∃ n, Walk (unitNet r) u v n

noncomputable def distance (conn : Connected r) (u v : V) : ℕ := by
  classical
  exact Nat.find (conn u v)

theorem shortest {p : Func V} {D : Finset V} (conn : Connected r) :
    Admits (unitNet r) D p ↔ ∀ u ∈ D, ∀ v ∈ D, Cap D p u v (distance conn u v) := by
  classical
  exact ⟨fun h u hu v hv => h hu hv (Nat.find_spec (conn u v)),
    fun h u v _ hu hv w => (h u hu v hv).weaken (Nat.find_min' (conn u v) w)⟩

/-- The general spanning statement in shortest-path form. The output is a
finite sum of degree-n products. Each product has pairwise disjoint cuts. -/
theorem graphSpanning {p : Func V} {n : ℕ} (sym : ∀ x y, r x y → r y x)
    (conn : Connected r) (D : Finset V) (hp : Hom n p)
    (cap : ∀ u ∈ D, ∀ v ∈ D, Cap D p u v (distance conn u v)) :
    ∃ q, Nonempty (Formula r (Fin n) q) ∧ ∀ z, Zone D z → p z = q z := by
  have netSym : Sym (unitNet r) := fun x y _ h => ⟨sym x y h.1,h.2⟩
  obtain ⟨q,built,agree⟩ := spanning netSym D hp ((shortest conn).mpr cap)
  exact ⟨q,explicitSum (by simpa using built),agree⟩

end Kagome.Span
