import Kagome.Projection.Embedded

/-! Conservation of the total number of down spins by the ambient
projector. Slices do not need to have the same local flip number. -/
set_option autoImplicit false
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Finset

variable {V E F W : Type} [Fintype W]

theorem sector_hermitian (k : ℕ) : Hermitian (project k : Op W) := by
  intro ψ φ
  apply sum_congr rfl
  intro s _
  by_cases hs : s.card = k <;> simp [project_apply,hs]

theorem bra_separates {ψ : State W} (h : ∀ φ, bra φ ψ = 0) : ψ = 0 := by
  apply (mass_zero _).mp
  apply Complex.ofReal_injective
  rw [← bra_self,h,Complex.ofReal_zero]

variable [DecidableEq W] [Fintype F] (i : E ↪ W) (P : Patch V E F)

omit [Fintype W] in
theorem selected_conserves : Conserves (selected i P) :=
  Conserves.sum _ _ (fun _ => local_conserves _ _ _)

variable [Fintype E] [DecidableEq E]

theorem projection_conserves : Conserves (projection i P) := by
  intro k ψ
  have closed (φ : State W) : selected i P (project k (projection i P φ)) = 0 := by
    rw [selected_conserves i P k,projection_zero,map_zero]
  have h : projection i P (project k (ψ - projection i P ψ)) = 0 := by
    apply bra_separates
    intro φ
    rw [projection_hermitian i P,sector_hermitian k]
    exact residual_orthogonal i P _ _ (closed φ)
  rw [map_sub,map_sub,(projection_fixed i P _).mpr (closed ψ),sub_eq_zero] at h
  exact h

theorem projection_sector {k : ℕ} {ψ : State W} (h : Sector k ψ) :
    Sector k (projection i P ψ) := by
  rw [sector_iff,← projection_conserves i P k,(sector_iff _ _).mp h]

theorem mass_split_projection (ψ : State W) :
    mass ψ = mass (projection i P ψ) + mass (ψ - projection i P ψ) := by
  let x := projection i P ψ
  let y := ψ - x
  have hxy : bra x y = 0 := residual_orthogonal i P ψ _ (projection_zero i P ψ)
  have hyx : bra y x = 0 := by rw [bra_swap,hxy,map_zero]
  have eq : ψ = x + y := (add_sub_cancel _ _).symm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← bra_self,← bra_self,← bra_self]
  change bra ψ ψ = bra x x + bra y y
  rw [eq,bra_add,map_add,map_add,hxy,hyx,add_zero,zero_add]

end Kagome.Projection
