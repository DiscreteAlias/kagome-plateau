import Kagome.Spin.Operators

/-! XXZ bonds in the physical down-spin basis. These are matrix elements on
the frozen subspace. Hopping out of that subspace is allowed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset

variable {E : Type} [DecidableEq E] {f j : E} {ψ φ : State E}

/-- No basis word of nonzero amplitude contains a down spin at f. -/
def Frozen (f : E) (ψ : State E) : Prop := ∀ w, f ∈ w → ψ w = 0

theorem Frozen.raise_zero (h : Frozen f ψ) : raise f ψ = 0 := by
  funext w
  rw [raise_apply]
  split
  · rfl
  · exact h _ (mem_insert_self _ _)

theorem Frozen.z_up (h : Frozen f ψ) : sz f ψ = (1/2 : ℂ) • ψ := by
  funext w
  by_cases m : f ∈ w
  · simp [sz_apply, m, h w m]
  · simp [sz_apply, m]

noncomputable def transverse (i j : E) : Op E := sx i * sx j + sy i * sy j
noncomputable def bond (Δ : ℝ) (i j : E) : Op E :=
  transverse i j + (Δ : ℂ) • (sz i * sz j)

/-- Part left on a bond after moving its constant and one-site terms
to the polarized reference and to the effective field. -/
noncomputable def interaction (Δ : ℝ) (i j : E) : Op E :=
  transverse i j + (Δ : ℂ) • (number i * number j)

theorem bond_one (i j : E) : bond 1 i j = exchange i j := by
  simp [bond, transverse, exchange]

theorem bond_expand (Δ : ℝ) (i j : E) :
    bond Δ i j = interaction Δ i j + ((Δ:ℂ)/4) • (1 : Op E)
      - ((Δ:ℂ)/2) • (number i + number j) := by
  unfold bond interaction sz
  simp only [mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
  module

variable [Fintype E]

/-- The two orientations are counted with hopping coefficient 1/2. -/
theorem transverse_element (ne : f ≠ j) (ψ φ : State E) :
    bra ψ (transverse f j φ) = (1/2 : ℂ) *
      (bra (raise j ψ) (raise f φ) + bra (raise f ψ) (raise j φ)) := by
  rw [transverse, xy_identity, other_site ne, LinearMap.smul_apply, map_smul,
    smul_eq_mul, LinearMap.add_apply, map_add, Module.End.mul_apply, Module.End.mul_apply,
    adjoint, adjoint]

theorem Frozen.transverse_zero (h : Frozen f ψ) (k : Frozen f φ) (ne : f ≠ j) :
    bra ψ (transverse f j φ) = 0 := by
  rw [transverse_element ne, h.raise_zero, k.raise_zero, map_zero,
    bra_swap (0 : State E), map_zero, map_zero, add_zero, mul_zero]

theorem Frozen.longitudinal (h : Frozen f ψ) (j : E) (φ : State E) :
    bra ψ ((sz f * sz j) φ) = (1/2 : ℂ) * bra ψ (sz j φ) := by
  have off : number f ψ = 0 := by rw [← lower_raise, Module.End.mul_apply, h.raise_zero, map_zero]
  let x := sz j φ
  change bra ψ ((1/2:ℂ) • x - number f x) = (1/2:ℂ) * bra ψ x
  rw [map_sub, map_smul, smul_eq_mul, number_adjoint, off, bra_swap (0 : State E),
    map_zero, map_zero, sub_zero]

theorem Frozen.bond_element (h : Frozen f ψ) (k : Frozen f φ) (ne : f ≠ j) (Δ : ℝ) :
    bra ψ (bond Δ f j φ) = ((Δ:ℂ)/2) * bra ψ (sz j φ) := by
  rw [bond, LinearMap.add_apply, map_add, h.transverse_zero k ne,
    LinearMap.smul_apply, map_smul, smul_eq_mul, h.longitudinal]
  ring

/-- The field at the frozen site has the same contribution as in the vacuum. -/
theorem Frozen.field (h : Frozen f ψ) :
    bra ψ (sz f ψ) = (1/2 : ℂ) * mass ψ := by
  rw [h.z_up, map_smul, smul_eq_mul, bra_self]

theorem interaction_element (ne : f ≠ j) (Δ : ℝ) (ψ : State E) :
    bra ψ (interaction Δ f j ψ) =
      (1/2 : ℂ) * (bra (raise j ψ) (raise f ψ) + bra (raise f ψ) (raise j ψ))
      + (Δ:ℂ) * bra (number f ψ) (number j ψ) := by
  rw [interaction, LinearMap.add_apply, map_add, transverse_element ne,
    LinearMap.smul_apply,map_smul,smul_eq_mul,Module.End.mul_apply,number_adjoint]

end Kagome.Variational
