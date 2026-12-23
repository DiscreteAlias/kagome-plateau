import Kagome.Disk.Routes

/-!
Witnesses for the algebraic interface. Starting with assigned cuts, construct
a symmetric multilinear form that is nonzero on the specified word. Its
diagonal is one cut product times the factorial. We check face cancellation
and pair exclusion directly. No Hilbert-space operator identification is used.
-/

set_option autoImplicit false

namespace Kagome.Disk

open Finset

variable {V E F I : Type*} [Fintype V] [DecidableEq V] [Fintype E]

noncomputable def row (P : Patch V E F) (A : V → Bool) : (E → ℂ) →ₗ[ℂ] ℂ where
  toFun x := cutForm A (P.boundary x)
  map_add' x y := by
    simp only [cutForm, Patch.boundary, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c x := by
    simp only [cutForm, Patch.boundary, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp_rw [mul_left_comm (mark A _) c]
    rw [Finset.mul_sum]

variable {P : Patch V E F}

theorem cancelRow [DecidableEq E] (A : V → Bool) (f : F) :
    row P A (atom (P.a f) + atom (P.b f) + atom (P.c f)) = 0 := by
  rw [map_add, map_add]
  change cutForm A (P.boundary (atom (P.a f))) + cutForm A (P.boundary (atom (P.b f))) +
    cutForm A (P.boundary (atom (P.c f))) = 0
  rw [entry, entry, entry, P.ab, P.bc, P.ca]
  abel

variable [Fintype I] [DecidableEq I] {w : I → E}

noncomputable def witness (a : Assignment P w) :
    MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ :=
  ∑ σ : Equiv.Perm I, MultilinearMap.domDomCongr σ
    ((MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap (fun i => row P (a.cut i)))

theorem witnessValue (a : Assignment P w) (x : I → E → ℂ) :
    witness a x = ∑ σ : Equiv.Perm I, ∏ i, row P (a.cut i) (x (σ i)) := by
  rw [witness, MultilinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

theorem witnessSymmetric (a : Assignment P w) (x : I → E → ℂ) (τ : Equiv.Perm I) :
    witness a (fun i => x (τ i)) = witness a x := by
  rw [witnessValue, witnessValue]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

/-- One product, with its normalization recorded in the scalar coefficient. -/
noncomputable def witnessExpansion (a : Assignment P w) : Expansion P (witness a) Unit where
  coeff _ := (Fintype.card I).factorial
  cuts _ := a.cut
  separated _ := a.apart
  diagonal x := by
    rw [witnessValue, Finset.sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
    simp only [Fintype.sum_unique]
    rfl

variable [DecidableEq E]

theorem witnessNonzero (a : Assignment P w) :
    witness a (fun i => atom (w i)) ≠ 0 := by
  rw [witnessValue, Finset.sum_eq_single (Equiv.refl I)]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      (entry_ne_zero P (a.cut i) (w i)).mpr (a.selected i)
  · intro σ _ ne
    by_contra nz
    apply ne
    ext i
    have hc := (entry_ne_zero P (a.cut i) (w (σ i))).mp
      ((Finset.prod_ne_zero_iff.mp nz) i (mem_univ _))
    exact (onlyAssigned a hc).symm
  · exact fun h => False.elim (h (mem_univ _))

theorem witnessCancels (a : Assignment P w) (x : I → E → ℂ) (i : I) (f : F)
    (hx : x i = atom (P.a f) + atom (P.b f) + atom (P.c f)) : witness a x = 0 := by
  rw [witnessValue]
  apply Finset.sum_eq_zero
  intro σ _
  apply Finset.prod_eq_zero (mem_univ (σ.symm i))
  rw [Equiv.apply_symm_apply, hx, cancelRow]

/-- Two occupied slots on one face give zero, even if the two edges coincide. -/
theorem witnessExcludesPair (a : Assignment P w) (x : I → E → ℂ) {i j : I} (ne : i ≠ j)
    {f : F} {u v : E} (hu : P.onFace f u) (hv : P.onFace f v)
    (xi : x i = atom u) (xj : x j = atom v) : witness a x = 0 := by
  rw [witnessValue]
  apply Finset.sum_eq_zero
  intro σ _
  by_contra nz
  have all := Finset.prod_ne_zero_iff.mp nz
  have cu := all (σ.symm i) (mem_univ _)
  have cv := all (σ.symm j) (mem_univ _)
  rw [Equiv.apply_symm_apply, xi] at cu
  rw [Equiv.apply_symm_apply, xj] at cv
  have hu' := (entry_ne_zero P (a.cut (σ.symm i)) u).mp cu
  have hv' := (entry_ne_zero P (a.cut (σ.symm j)) v).mp cv
  exact ne (σ.symm.injective (assignedFaces a ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩))

end Kagome.Disk
