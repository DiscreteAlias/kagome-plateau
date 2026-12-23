import Kagome.Plateau.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! A normalized periodic eigenvector for each of the three colors,
with the same energy at every real field. -/
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T)
  (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1) (a : Color3)

def filling (T : Type) [Fintype T] : ℕ := Fintype.card T / 3

noncomputable def periodicState : Vec (Spins T) :=
  unitFactor (crystal u v χ a) • crystal u v χ a

noncomputable def reference (T : Type) [Fintype T] (J h : ℝ) :=
  polarized T J + (3*J-h) * spinValue (Spins T) (filling T)

noncomputable def density (J h : ℝ) : ℝ := J/2 - h/2 - (3*J-h)/9

theorem crystal_unit : size (periodicState u v χ a) = 1 :=
  normalized (crystal_ne u v χ a)

include hu in
theorem crystal_pure : Pure (filling T) (periodicState u v χ a) :=
  pure_scale (crystal_sector u v χ hu a) _

include hu hv in
theorem crystal_kernel : K u v (periodicState u v χ a) = 0 := by
  have h : K u v (crystal u v χ a) = 0 := by
    rw [K,LinearMap.sum_apply]
    exact sum_eq_zero fun f _ => triple_zero _ _ _ (crystal_cancel u v χ hu hv a f)
  rw [periodicState,map_smul,h,smul_zero]

theorem eval_at {ψ : Vec (Spins T)} (p : Pure (filling T) ψ) (zero : K u v ψ = 0)
    (J h : ℝ) : H u v J h ψ = (reference T J h : ℂ) • ψ := by
  rw [field_shift,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
    zero,smul_zero,zero_add,LinearMap.smul_apply,Module.End.one_apply,LinearMap.smul_apply,
    moment_eigen p,smul_smul,← add_smul,reference,Complex.ofReal_add,Complex.ofReal_mul]

include hu hv in
theorem crystal_eigen (J h : ℝ) :
    H u v J h (periodicState u v χ a) =
      (reference T J h : ℂ) • periodicState u v χ a :=
  eval_at u v (crystal_pure u v χ hu a) (crystal_kernel u v χ hu hv a) J h

include hu hv in
theorem crystal_value (J h : ℝ) :
    form (H u v J h) (periodicState u v χ a) = reference T J h := by
  rw [form_eigen (crystal_eigen u v χ hu hv a J h),crystal_unit,mul_one]

omit [DecidableEq T] in
include hu in
theorem spins_eq : Fintype.card (Spins T) = 9 * filling T := by
  have := cell_count u χ hu 0
  have := spin_count u χ hu 0
  unfold filling
  omega

omit [DecidableEq T] in
include hu in
theorem density_formula (J h : ℝ) :
    reference T J h = (Fintype.card (Spins T) : ℝ) * density J h := by
  have eq : Fintype.card T = 3 * filling T := by
    unfold filling
    have := cell_count u χ hu 0
    omega
  rw [reference,polarized,spinValue,density,spins_eq u χ hu,show
    Fintype.card (Cells T) = 2 * Fintype.card T by
      unfold Cells; rw [Fintype.card_prod,Fintype.card_bool,mul_comm],eq]
  push_cast
  ring

end Kagome.Plateau
