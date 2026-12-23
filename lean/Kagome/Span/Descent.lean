import Kagome.Disk.Degree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Module.Projective

/-! Descent through the signed vertex boundary. The disk topology enters
only through ExactFaces, a precise linear statement on the incidence matrix. -/

set_option autoImplicit false
namespace Kagome.Span
open Kagome.Disk Finset

variable {V E F I : Type*} [Fintype E] [DecidableEq V]

noncomputable def bd (P : Patch V E F) : (E → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun := P.boundary
  map_add' x y := by
    ext v
    simp [Patch.boundary, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext v
    simp [Patch.boundary, mul_assoc, Finset.mul_sum]

variable [DecidableEq E]

noncomputable def face (P : Patch V E F) (f : F) : E → ℂ :=
  atom (P.a f) + atom (P.b f) + atom (P.c f)

def ExactFaces (P : Patch V E F) : Prop :=
  LinearMap.ker (bd P) ≤ Submodule.span ℂ (Set.range (face P))

theorem boundaryFace (P : Patch V E F) (f : F) : bd P (face P f) = 0 := by
  rw [face, map_add, map_add]
  funext v
  simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply,
    boundaryAtom, P.ab, P.bc, P.ca]
  abel

theorem exact_iff (P : Patch V E F) : ExactFaces P ↔
    LinearMap.ker (bd P) = Submodule.span ℂ (Set.range (face P)) := by
  have rev : Submodule.span ℂ (Set.range (face P)) ≤ LinearMap.ker (bd P) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    exact boundaryFace P f
  exact ⟨fun h => le_antisymm h rev, fun h => le_of_eq h⟩

variable [DecidableEq I] {P : Patch V E F}
  {B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ}

theorem killsCycle (exactP : ExactFaces P) (eqs : FaceEquations P B)
    (x : I → E → ℂ) (i : I) (hx : bd P (x i) = 0) : B x = 0 := by
  have span : Submodule.span ℂ (Set.range (face P)) ≤
      LinearMap.ker (B.toLinearMap x i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, MultilinearMap.toLinearMap_apply]
    exact eqs.boundary _ i f (Function.update_self i _ _)
  have h := LinearMap.mem_ker.mp (span (exactP (LinearMap.mem_ker.mpr hx)))
  rwa [MultilinearMap.toLinearMap_apply, Function.update_eq_self] at h

variable [Fintype I]

/-- This condition on the form is the zero-period case, even on a patch
where some cycles are outside the span of face boundaries. -/
def KillsCycles (P : Patch V E F) (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ) : Prop :=
  ∀ (x : I → E → ℂ) (i : I), bd P (x i) = 0 → B x = 0

omit [DecidableEq E] in
theorem sameBoundary (hB : KillsCycles P B)
    (x y : I → E → ℂ) (h : ∀ i, bd P (x i) = bd P (y i)) : B x = B y := by
  have z : B ((x-y) + y) = B y := by
    rw [B.map_add_univ, Finset.sum_eq_single (∅ : Finset I)]
    · simp
    · intro s _ ne
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      apply hB _ i
      rw [Finset.piecewise_eq_of_mem _ _ _ hi, Pi.sub_apply, map_sub, h i, sub_self]
    · simp
  rwa [sub_add_cancel] at z

omit [DecidableEq E] in
/-- A linear section on the image, extended arbitrarily off the image. -/
theorem sectionExists (P : Patch V E F) :
    ∃ L : (V → ℂ) →ₗ[ℂ] (E → ℂ), ∀ x, bd P (L (bd P x)) = bd P x := by
  obtain ⟨s,hs⟩ := (bd P).rangeRestrict.exists_rightInverse_of_surjective
    (bd P).range_rangeRestrict
  obtain ⟨L,hL⟩ := s.exists_extend
  refine ⟨L, fun x => ?_⟩
  let z := (bd P).rangeRestrict x
  have t : L (bd P x) = s z := LinearMap.congr_fun hL z
  rw [t]
  exact congrArg Subtype.val (LinearMap.congr_fun hs z)

omit [DecidableEq E] in
theorem descent_iff : KillsCycles P B ↔
    ∃ C : MultilinearMap ℂ (fun _ : I => V → ℂ) ℂ,
      ∀ x : I → E → ℂ, C (fun i => bd P (x i)) = B x := by
  constructor
  · intro h
    obtain ⟨L,hL⟩ := sectionExists P
    exact ⟨B.compLinearMap (fun _ => L),
      fun x => sameBoundary h (fun i => L (bd P (x i))) x (fun i => hL _)⟩
  · rintro ⟨C,eq⟩ x i hx
    rw [← eq x]
    exact C.map_coord_zero i hx

theorem descend (exactP : ExactFaces P) (eqs : FaceEquations P B) :
    ∃ C : MultilinearMap ℂ (fun _ : I => V → ℂ) ℂ,
      (∀ x : I → E → ℂ, C (fun i => bd P (x i)) = B x) ∧
      ∀ (x : I → V → ℂ) (σ : Equiv.Perm I), C (fun i => x (σ i)) = C x := by
  obtain ⟨L,hL⟩ := sectionExists P
  refine ⟨B.compLinearMap (fun _ => L), ?_, ?_⟩
  · exact fun x => sameBoundary (killsCycle exactP eqs) (fun i => L (bd P (x i))) x (fun i => hL _)
  · exact fun x σ => eqs.symmetric (fun i => L (x i)) σ

end Kagome.Span
