import Kagome.Spin.Operators
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Move the old coordinate space to ℓ² before taking orthogonal complements.
In particular we never use the sup norm on a function space for probabilities. -/
set_option autoImplicit false
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Finset

variable {V E F : Type} [Fintype E]

abbrev Hilb (E : Type) := EuclideanSpace ℂ (Finset E)

noncomputable def coords (E : Type) [Fintype E] : Hilb E ≃ₗ[ℂ] State E :=
  (EuclideanSpace.equiv (Finset E) ℂ).toLinearEquiv

theorem inner_coords (x y : Hilb E) :
    inner ℂ x y = bra (coords E x) (coords E y) := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl (fun s _ => (RCLike.inner_apply _ _).trans (mul_comm _ _))

theorem norm_coords (x : Hilb E) : ‖x‖ ^ 2 = mass (coords E x) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),inner_coords,bra_self,
    RCLike.re_to_complex,Complex.ofReal_re]

variable [DecidableEq E] [Fintype F] (P : Patch V E F)

noncomputable def matrixK : Module.End ℂ (Hilb E) :=
  (coords E).symm.toLinearMap.comp ((K P).comp (coords E).toLinearMap)

theorem coords_matrix (x : Hilb E) :
    coords E (matrixK P x) = K P (coords E x) := (coords E).apply_symm_apply _

theorem matrix_symm : (matrixK P).IsSymmetric := by
  intro x y
  rw [inner_coords,inner_coords,coords_matrix,coords_matrix,K_hermitian P]

theorem matrix_form (x : Hilb E) :
    RCLike.re (inner ℂ (matrixK P x) x) = weight P (coords E x) := by
  rw [matrix_symm P x x,inner_coords,coords_matrix,gram,RCLike.re_to_complex,
    Complex.ofReal_re]

noncomputable def zeroSpace := LinearMap.ker (matrixK P)

theorem mem_zero (x : Hilb E) :
    x ∈ zeroSpace P ↔ K P (coords E x) = 0 := by
  rw [zeroSpace,LinearMap.mem_ker,← coords_matrix]
  exact (map_eq_zero_iff (coords E) (coords E).injective).symm

noncomputable def kernelProj : Op E :=
  (coords E).toLinearMap.comp
    ((zeroSpace P).starProjection.toLinearMap.comp (coords E).symm.toLinearMap)

theorem kernelProj_apply (x : Hilb E) :
    kernelProj P (coords E x) = coords E ((zeroSpace P).starProjection x) := by
  change coords E ((zeroSpace P).starProjection ((coords E).symm (coords E x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem kernelProj_zero (ψ : State E) : K P (kernelProj P ψ) = 0 := by
  obtain ⟨x,rfl⟩ := (coords E).surjective ψ
  rw [kernelProj_apply,← mem_zero,Submodule.starProjection_apply]
  exact Subtype.property _

theorem kernelProj_fixed (ψ : State E) : kernelProj P ψ = ψ ↔ K P ψ = 0 := by
  obtain ⟨x,rfl⟩ := (coords E).surjective ψ
  rw [kernelProj_apply,(coords E).injective.eq_iff,Submodule.starProjection_eq_self_iff,mem_zero]

theorem kernelProj_hermitian : Hermitian (kernelProj P) := by
  intro ψ φ
  obtain ⟨x,rfl⟩ := (coords E).surjective ψ
  obtain ⟨y,rfl⟩ := (coords E).surjective φ
  rw [kernelProj_apply,kernelProj_apply,← inner_coords,← inner_coords,
    Submodule.inner_starProjection_left_eq_right]

theorem residual_weight (ψ : State E) :
    weight P (ψ - kernelProj P ψ) = weight P ψ := by
  apply Complex.ofReal_injective
  rw [← gram,← gram,K_hermitian P,map_sub (K P),kernelProj_zero,sub_zero,map_sub,
    K_hermitian P ψ ψ,← K_hermitian P ψ (kernelProj P ψ),kernelProj_zero,map_zero,sub_zero]

end Kagome.Projection
