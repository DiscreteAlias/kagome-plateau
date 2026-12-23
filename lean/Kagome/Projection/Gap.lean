import Kagome.Projection.Local
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! The finite-dimensional Rayleigh theorem on the orthogonal complement
of the full kernel. There is no spectral assumption on the ambient system. -/
set_option autoImplicit false
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk
open scoped InnerProductSpace

variable {V E F : Type} [Fintype E] [DecidableEq E] [Fintype F] (P : Patch V E F)

noncomputable def excited := (zeroSpace P)ᗮ

theorem matrix_range (x : Hilb E) : matrixK P x ∈ excited P := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  rw [← matrix_symm P u x,show matrixK P u = 0 from LinearMap.mem_ker.mp hu,inner_zero_left]

noncomputable def compression : Module.End ℂ (excited P) :=
  (matrixK P).restrict (fun x _ => matrix_range P x)

theorem restricted_eigen {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] {A : Module.End ℂ X} (hs : A.IsSymmetric)
    (D : Submodule ℂ X) [Nontrivial D] (h : ∀ x ∈ D, A x ∈ D) :
    Module.End.HasEigenvalue (A.restrict h)
      ((⨅ x : {x : D // x ≠ 0},
        RCLike.re (inner ℂ (A.restrict h x.val) x.val) / ‖x.val‖ ^ 2 : ℝ) : ℂ) :=
  (hs.restrict_invariant h).hasEigenvalue_iInf_of_finiteDimensional

theorem compression_form (x : excited P) :
    RCLike.re (inner ℂ (compression P x) x) = weight P (coords E x.val) :=
  matrix_form P x.val

/-- The scalar depends only on the isolated patch. -/
noncomputable def gap : ℝ :=
  ⨅ x : {x : excited P // x ≠ 0},
    RCLike.re (inner ℂ (compression P x.val) x.val) / ‖x.val‖ ^ 2

theorem gap_le (x : excited P) : gap P * mass (coords E x.val) ≤ weight P (coords E x.val) := by
  by_cases hx : x = 0
  · simp only [hx,Submodule.coe_zero,map_zero,(mass_zero _).mpr rfl,mul_zero]
    exact weight_nonneg _ _
  rw [← norm_coords,← compression_form]
  change gap P * ‖x‖ ^ 2 ≤ _
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp
  unfold gap
  apply ciInf_le _ (⟨x,hx⟩ : {x : excited P // x ≠ 0})
  refine ⟨0,?_⟩
  rintro _ ⟨y,rfl⟩
  dsimp only
  rw [compression_form]
  exact div_nonneg (weight_nonneg _ _) (sq_nonneg _)

theorem patch_residual (ψ : State E) :
    gap P * mass (ψ - kernelProj P ψ) ≤ weight P ψ := by
  obtain ⟨x,rfl⟩ := (coords E).surjective ψ
  rw [← residual_weight P (coords E x),kernelProj_apply,← map_sub]
  exact gap_le P ⟨_, (zeroSpace P).sub_starProjection_mem_orthogonal x⟩

theorem excited_nontrivial (h : ∃ ψ, K P ψ ≠ 0) : Nontrivial (excited P) := by
  obtain ⟨ψ,hψ⟩ := h
  obtain ⟨x,rfl⟩ := (coords E).surjective ψ
  refine ⟨⟨⟨matrixK P x,matrix_range P x⟩,0,?_⟩⟩
  intro eq
  apply hψ
  rw [← coords_matrix,show matrixK P x = 0 from Submodule.coe_eq_zero.mpr eq,map_zero]

theorem excited_positive (x : excited P) (hx : x ≠ 0) :
    0 < weight P (coords E x.val) := by
  apply lt_of_le_of_ne (weight_nonneg _ _)
  intro z
  have hz := (mem_zero P x.val).mpr (cancels_kernel (weight_zero z.symm))
  have h := (Submodule.mem_orthogonal _ _).mp x.property x.val hz
  exact hx (Submodule.coe_eq_zero.mp (inner_self_eq_zero.mp h))

theorem eigen_weight {μ : ℝ} {ψ : State E} (h : K P ψ = (μ : ℂ) • ψ) :
    weight P ψ = μ * mass ψ := by
  apply Complex.ofReal_injective
  rw [← gram,h,map_smul,smul_eq_mul,bra_self,Complex.ofReal_mul]

/-- Nonzero K suffices. A positive-sized grid supplies this witness explicitly. -/
theorem gap_attained (h : ∃ ψ, K P ψ ≠ 0) :
    0 < gap P ∧ ∃ ψ : State E, ψ ≠ 0 ∧ K P ψ = (gap P : ℂ) • ψ := by
  letI := excited_nontrivial P h
  have hev : (compression P).HasEigenvalue (gap P : ℂ) :=
    restricted_eigen (matrix_symm P) (excited P) (fun x _ => matrix_range P x)
  obtain ⟨x,hx⟩ := hev.exists_hasEigenvector
  have hv : matrixK P x.val = (gap P : ℂ) • x.val :=
    congrArg (fun y : excited P => y.val) hx.apply_eq_smul
  have he : K P (coords E x.val) = (gap P : ℂ) • coords E x.val := by
    rw [← coords_matrix,hv,map_smul]
  have nz : coords E x.val ≠ 0 := fun hz =>
    hx.2 (Submodule.coe_eq_zero.mp ((map_eq_zero_iff _ (coords E).injective).mp hz))
  refine ⟨?_,coords E x.val,nz,he⟩
  have hp := excited_positive P x hx.2
  rw [eigen_weight P he] at hp
  exact pos_of_mul_pos_left hp (mass_nonneg _)

theorem gap_le_eigen {μ : ℝ} (hμ : 0 < μ) {ψ : State E} (nz : ψ ≠ 0)
    (h : K P ψ = (μ : ℂ) • ψ) : gap P ≤ μ := by
  obtain ⟨x,rfl⟩ := (coords E).surjective ψ
  have eq : matrixK P x = (μ : ℂ) • x := by
    apply (coords E).injective
    rw [coords_matrix,map_smul,h]
  have ne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hx : x ∈ excited P := by
    have hr := (excited P).smul_mem (μ : ℂ)⁻¹ (matrix_range P x)
    rwa [eq,inv_smul_smul₀ ne] at hr
  have pos := lt_of_le_of_ne (mass_nonneg (coords E x)) (Ne.symm (mt (mass_zero _).mp nz))
  apply le_of_mul_le_mul_right _ pos
  rw [← eigen_weight P h]
  exact gap_le P ⟨x,hx⟩

theorem gap_first (h : ∃ ψ, K P ψ ≠ 0) :
    IsLeast {μ : ℝ | 0 < μ ∧ ∃ ψ : State E, ψ ≠ 0 ∧ K P ψ = (μ : ℂ) • ψ} (gap P) := by
  refine ⟨gap_attained P h,?_⟩
  rintro μ ⟨hp,ψ,nz,he⟩
  exact gap_le_eigen P hp nz he

end Kagome.Projection
