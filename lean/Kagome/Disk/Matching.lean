import Kagome.Disk.Polarization
import Kagome.Disk.Patch

/-!
From values of a symmetric form on the edge space to pairwise separated
cuts, using a diagonal expansion on the actual vertex boundary. This is the
interface to the spanning theorem in Kagome.Span.Bridge. No extension of a form on
zero-sum vertex coordinates to arbitrary vertex vectors is required.
-/

set_option autoImplicit false

namespace Kagome.Disk

open Finset

variable {V E F I J : Type*}

noncomputable def atom {X : Type*} [DecidableEq X] (x : X) : X → ℂ :=
  fun y => if y = x then 1 else 0

noncomputable def mark (A : V → Bool) (v : V) : ℂ := if A v then 1 else 0

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

noncomputable def Patch.boundary (P : Patch V E F) (x : E → ℂ) (v : V) : ℂ :=
  ∑ e, x e * (atom (P.dst e) v - atom (P.src e) v)

noncomputable def cutForm (A : V → Bool) (z : V → ℂ) : ℂ := ∑ v, mark A v * z v

omit [Fintype V] in
theorem boundaryAtom (P : Patch V E F) (e : E) (v : V) :
    P.boundary (atom e) v = atom (P.dst e) v - atom (P.src e) v := by
  simp [Patch.boundary, atom, ite_mul]

omit [Fintype V] [DecidableEq E] in
theorem boundarySum (P : Patch V E F) (s : Finset I) (x : I → E → ℂ) (v : V) :
    P.boundary (∑ i ∈ s, x i) v = ∑ i ∈ s, P.boundary (x i) v := by
  simp only [Patch.boundary, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem formSum (A : V → Bool) (s : Finset I) (x : I → V → ℂ) :
    cutForm A (fun v => ∑ i ∈ s, x i v) = ∑ i ∈ s, cutForm A (x i) := by
  simp only [cutForm, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem entry (P : Patch V E F) (A : V → Bool) (e : E) :
    cutForm A (P.boundary (atom e)) = mark A (P.dst e) - mark A (P.src e) := by
  simp only [cutForm, boundaryAtom, mul_sub, Finset.sum_sub_distrib]
  simp [atom, mul_ite]

theorem entry_ne_zero (P : Patch V E F) (A : V → Bool) (e : E) :
    cutForm A (P.boundary (atom e)) ≠ 0 ↔ P.cross A e := by
  rw [entry, Patch.cross, mark, mark]
  cases A (P.src e) <;> cases A (P.dst e) <;> simp

theorem entrySum (P : Patch V E F) (A : V → Bool) (w : I → E) (s : Finset I) :
    cutForm A (P.boundary (∑ j ∈ s, atom (w j))) =
      ∑ j ∈ s, cutForm A (P.boundary (atom (w j))) := by
  have h : P.boundary (∑ j ∈ s, atom (w j)) =
      fun v => ∑ j ∈ s, P.boundary (atom (w j)) v :=
    funext (boundarySum P s (fun j => atom (w j)))
  rw [h]
  exact formSum A s (fun j => P.boundary (atom (w j)))

/-- A support uses at most one cut of any given product on each edge. -/
def Separated (P : Patch V E F) (A : I → V → Bool) : Prop :=
  ∀ i j e, P.cross (A i) e → P.cross (A j) e → i = j

/-- Index the selected cuts in the order of the occupied edges. -/
structure Assignment (P : Patch V E F) (w : I → E) where
  cut : I → V → Bool
  selected : ∀ i, P.cross (cut i) (w i)
  apart : Separated P cut

variable {P : Patch V E F} {w : I → E}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem onlyAssigned (a : Assignment P w) {i j : I} (h : P.cross (a.cut i) (w j)) :
    i = j :=
  a.apart i j (w j) h (a.selected j)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem assignedFaces (a : Assignment P w) {i j : I} {f : F}
    (hi : P.visits (P.cross (a.cut i)) f) (hj : P.visits (P.cross (a.cut j)) f) : i = j := by
  by_contra h
  exact exclusive P (fun e he hd => h (a.apart i j e he hd)) hi hj

variable [Fintype I] [DecidableEq I] [Fintype J]

/-- The expansion premise is an equality on diagonal edge inputs.
The index J labels terms in a finite sum, I labels slots within one product. -/
structure Expansion (P : Patch V E F)
    (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ) (J : Type*) [Fintype J] where
  coeff : J → ℂ
  cuts : J → I → V → Bool
  separated : ∀ t, Separated P (cuts t)
  diagonal : ∀ x : E → ℂ, B (fun _ => x) =
    ∑ t, coeff t * ∏ i, cutForm (cuts t i) (P.boundary x)

theorem assignFromExpansion (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ)
    (hs : ∀ (x : I → E → ℂ) (σ : Equiv.Perm I), B (fun i => x (σ i)) = B x)
    (exp : Expansion P B J) (hn : B (fun i => atom (w i)) ≠ 0) :
    Nonempty (Assignment P w) := by
  let m := fun t i j => cutForm (exp.cuts t i) (P.boundary (atom (w j)))
  have diag (s : Finset I) : B (fun _ => ∑ j ∈ s, atom (w j)) =
      ∑ t, exp.coeff t * ∏ i, ∑ j ∈ s, m t i j := by
    rw [exp.diagonal]
    apply Finset.sum_congr rfl
    intro t _
    apply congrArg (exp.coeff t * ·)
    exact Finset.prod_congr rfl fun i _ => entrySum P (exp.cuts t i) w s
  obtain ⟨t, _, σ, good⟩ :=
    selectPermutation B (fun i => atom (w i)) (hs (fun i => atom (w i))) exp.coeff m diag hn
  refine ⟨⟨fun i => exp.cuts t (σ.symm i), ?_, ?_⟩⟩
  · intro i
    have h := (entry_ne_zero P (exp.cuts t (σ.symm i)) (w (σ (σ.symm i)))).mp
      (good (σ.symm i))
    simpa only [Equiv.apply_symm_apply] using h
  · exact fun _ _ e hi hj => σ.symm.injective (exp.separated t _ _ e hi hj)

end Kagome.Disk
