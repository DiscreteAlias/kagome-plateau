import Kagome.Span.Graph

/-! Instantiate spanning on an exact triangular patch. A section on the
image of the boundary map suffices, even without a connectivity hypothesis. -/
set_option autoImplicit false
namespace Kagome.Span
open Finset Kagome.Disk

variable {E V I F : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

theorem diagonalHom (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ)
    (L : Vec V →ₗ[ℂ] (E → ℂ)) : Hom (Fintype.card I) (fun z => B (fun _ => L z)) := by
  let coord (r : I → E) (i : I) : Vec V →ₗ[ℂ] ℂ := (LinearMap.proj (r i)).comp L
  let term (r : I → E) (z : Vec V) :=
    B (fun i => atom (r i)) * ∏ i, coord r i z
  have eq (z : Vec V) : B (fun _ => L z) = ∑ r, term r z := by
    have e := B.map_sum (α := fun _ => E) (fun _ j => (L z) j • atom j)
    simp only [basisSum] at e
    apply e.trans
    apply Finset.sum_congr rfl
    intro r _
    rw [B.map_smul_univ (fun i => L z (r i)) (fun i => atom (r i)), smul_eq_mul, mul_comm]
    rfl
  simp_rw [eq]
  apply homSum univ term
  intro r _
  have h := homProduct univ (coord r)
  rw [card_univ] at h
  exact h.scale _

variable {B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ}

omit [Fintype E] in
theorem oneEdgeLine (sq : SquareFree B) (x : E → ℂ) (e : E) (c : ℂ) :
    Line 1 (fun t => B (fun _ => x + t • (c • atom e))) := by
  have eq (t : ℂ) := degreeCap sq (univ : Finset Unit) (fun _ => e) (fun _ => c) x t
  simp only [direction, Fintype.sum_unique, card_univ, Fintype.card_unit] at eq
  simp_rw [eq]
  apply lineSum _ (fun (s : Finset I) (t : ℂ) => t ^ s.card * B (s.piecewise (fun _ => c • atom e) (fun _ => x)))
  intro s hs
  have le := (mem_filter.mp hs).2
  rcases (show s.card = 0 ∨ s.card = 1 by omega) with h | h
  · simp only [h, pow_zero, one_mul]; exact lineConst _ _
  · simp only [h, pow_one]
    simpa only [zero_add] using lineAffine 0 (B (s.piecewise (fun _ => c • atom e) (fun _ => x)))

def edges (P : Patch V E F) (u v : V) : Prop :=
  ∃ e, (P.src e = u ∧ P.dst e = v) ∨ (P.src e = v ∧ P.dst e = u)

omit [Fintype E] [DecidableEq E] in
theorem edgesSym (P : Patch V E F) : Sym (unitNet (edges P)) := by
  rintro x y k ⟨⟨e,h⟩,hk⟩
  exact ⟨⟨e,h.symm⟩,hk⟩

variable [Fintype V] [DecidableEq V] {P : Patch V E F}

omit [DecidableEq E] in
theorem boundaryZone (P : Patch V E F) (x : E → ℂ) : Zone univ (bd P x) := by
  refine ⟨?_, by simp⟩
  change (∑ v, ∑ e, x e * (atom (P.dst e) v - atom (P.src e) v)) = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← mul_sum, sum_sub_distrib]
  simp [atom]

theorem edgeCap (hB : KillsCycles P B) (eqs : FaceEquations P B)
    (L : Vec V →ₗ[ℂ] (E → ℂ)) (hL : ∀ x, bd P (L (bd P x)) = bd P x)
    {u v : V} (h : edges P u v) :
    Cap univ (fun z => B (fun _ => L z)) u v 1 := by
  intro z _
  obtain ⟨e,head⟩ := h
  have ed : bd P (atom e) = diff (P.src e) (P.dst e) := funext (boundaryAtom P e)
  have lift : ∃ c : ℂ, bd P (c • atom e) = diff u v := by
    rcases head with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨1, by rw [one_smul, ed]⟩
    · exact ⟨-1, by rw [neg_one_smul,map_neg,ed]; unfold diff; abel⟩
  obtain ⟨c,hc⟩ := lift
  have hd : bd P (L (diff u v)) = bd P (c • atom e) := by rw [← hc,hL]
  have ff : (fun t : ℂ => B (fun _ => L (z + t • diff u v))) =
      fun t => B (fun _ => L z + t • (c • atom e)) := by
    funext t
    apply sameBoundary hB
    intro i
    rw [map_add, map_smul, map_add, map_add, map_smul, map_smul, hd]
  rw [ff]
  exact oneEdgeLine eqs.squareFree _ _ _

theorem allCaps (hB : KillsCycles P B) (eqs : FaceEquations P B)
    (L : Vec V →ₗ[ℂ] (E → ℂ)) (hL : ∀ x, bd P (L (bd P x)) = bd P x) :
    Admits (unitNet (edges P)) univ (fun z => B (fun _ => L z)) := by
  suffices aux : ∀ u v k, Walk (unitNet (edges P)) u v k →
      Cap univ (fun z => B (fun _ => L z)) u v k from fun _ _ _ _ _ w => aux _ _ _ w
  intro u v k w
  induction w with
  | here => exact capSelf _ _ _ _
  | step _ e ih =>
    obtain ⟨ed,rfl⟩ := e
    exact ih.join (edgeCap hB eqs L hL ed) (mem_univ _) (mem_univ _) (mem_univ _)

/-- A finite expansion with no prescribed bound on the number of summands. -/
structure Output (P : Patch V E F) (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ) where
  terms : Type
  finite : Fintype terms
  exp : Expansion P B terms

attribute [instance] Output.finite

theorem expansionOfCycles (hB : KillsCycles P B) (eqs : FaceEquations P B) :
    Nonempty (Output P B) := by
  obtain ⟨L,hL⟩ := sectionExists P
  obtain ⟨q,b,hq⟩ := spanning (edgesSym P) univ (diagonalHom B L) (allCaps hB eqs L hL)
  obtain ⟨A⟩ := explicitSum (I := I) b
  refine ⟨⟨A.terms,A.finite,⟨A.coeff,A.cuts,?_,?_⟩⟩⟩
  · exact fun t i j e hi hj => A.apart t _ _ ⟨e,.inl ⟨rfl,rfl⟩⟩ i j hi hj
  · intro x
    exact (sameBoundary hB (fun _ => x) (fun _ => L (bd P x))
      (fun _ => (hL x).symm)).trans ((hq _ (boundaryZone P x)).trans (A.value _))

theorem expansionFromFaces (ex : ExactFaces P) (eqs : FaceEquations P B) :
    Nonempty (Output P B) := expansionOfCycles (killsCycle ex eqs) eqs

theorem routeOfCycles (hB : KillsCycles P B) (reg : Regular P) (w : I → E)
    (eqs : FaceEquations P B) (hn : B (fun i => atom (w i)) ≠ 0) :
    ∃ routes, Routing P w routes := by
  obtain ⟨o⟩ := expansionOfCycles hB eqs
  exact routeFromExpansion reg w B eqs.symmetric o.exp hn

theorem routeFromFaces (ex : ExactFaces P) (reg : Regular P) (w : I → E)
    (eqs : FaceEquations P B) (hn : B (fun i => atom (w i)) ≠ 0) :
    ∃ routes, Routing P w routes :=
  routeOfCycles (killsCycle ex eqs) reg w eqs hn

theorem singleFromFaces (ex : ExactFaces P) (reg : Regular P) (w : I → E)
    (eqs : FaceEquations P B) (hn : B (fun i => atom (w i)) ≠ 0) :
    ∃ C : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ, FaceEquations P C ∧
      Nonempty (Expansion P C Unit) ∧ C (fun i => atom (w i)) ≠ 0 := by
  obtain ⟨o⟩ := expansionFromFaces ex eqs
  exact singleProductSuffices reg w B eqs.symmetric o.exp hn

end Kagome.Span
