import Kagome.Spin.Hamiltonian
import Kagome.Spin.Inner
import Mathlib.Tactic.Linarith

/-! Operator kernel and zero expectation are equivalent. The triangle
raising equations alone force every occupied pair on that face to vanish. -/
set_option autoImplicit false
namespace Kagome.Spin
open Kagome.Disk Finset

variable {V E F : Type} [DecidableEq E] {a b c : E} {ψ : State E}

theorem pair_raises (h : Q a b c ψ = 0) : raise a (raise b ψ) = 0 := by
  have ha := congrArg (raise a) h
  have hb := congrArg (raise b) h
  have hc := congrArg (raise c) h
  simp only [Q,LinearMap.add_apply,map_add,map_zero,raise_twice,zero_add,add_zero] at ha hb hc
  rw [raises_commute b a] at hb
  rw [raises_commute c a, raises_commute c b] at hc
  funext s
  have x := congrFun ha s
  have y := congrFun hb s
  have z := congrFun hc s
  simp only [Pi.add_apply, Pi.zero_apply] at x y z ⊢
  linear_combination (1/2 : ℂ) * x + (1/2 : ℂ) * y - (1/2 : ℂ) * z

theorem no_pair (ne : a ≠ b) (h : Q a b c ψ = 0) : (number a * number b) ψ = 0 := by
  rw [← lower_raise,← lower_raise b, mul_assoc,← mul_assoc (raise a), other_site ne,
    mul_assoc (lower b)]
  simp only [Module.End.mul_apply,pair_raises h,map_zero]

theorem local_zero (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (h : Q a b c ψ = 0) : localK a b c ψ = 0 := by
  have h' : Q b c a ψ = 0 := by rw [Q,add_comm _ (raise a),← add_assoc]; exact h
  have h'' : Q c a b ψ = 0 := by rw [Q,add_comm _ (raise b),← add_assoc]; exact h'
  simp only [localK,LinearMap.add_apply,LinearMap.smul_apply,no_pair ab h,
    no_pair bc h', no_pair ca h'', add_zero, Module.End.mul_apply,h,map_zero,smul_zero]

variable [Fintype E]

theorem Q_adjoint (a b c : E) (x y : State E) : bra x (Qdag a b c y) = bra (Q a b c x) y := by
  simp only [Q,Qdag,LinearMap.add_apply,map_add,bra_add,adjoint]

noncomputable def faceWeight (a b c : E) (ψ : State E) : ℝ :=
  1/2 * mass (Q a b c ψ) + mass ((number a * number b) ψ) +
    mass ((number b * number c) ψ) + mass ((number c * number a) ψ)

theorem local_square (a b c : E) (ψ : State E) :
    bra ψ (localK a b c ψ) = (faceWeight a b c ψ : ℂ) := by
  rw [localK,faceWeight]
  simp only [LinearMap.add_apply,map_add,LinearMap.smul_apply,map_smul,smul_eq_mul,
    pair_square,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [Module.End.mul_apply, Q_adjoint, bra_self]

theorem local_bound (a b c : E) (ψ : State E) :
    1/2 * mass (Q a b c ψ) ≤ faceWeight a b c ψ := by
  unfold faceWeight
  exact le_trans (le_add_of_nonneg_right (mass_nonneg _))
    (le_trans (le_add_of_nonneg_right (mass_nonneg _)) (le_add_of_nonneg_right (mass_nonneg _)))

theorem face_nonneg (a b c : E) (ψ : State E) : 0 ≤ faceWeight a b c ψ :=
  (mul_nonneg (by norm_num) (mass_nonneg _)).trans (local_bound _ _ _ _)

variable [Fintype F]

def Cancels (P : Patch V E F) (ψ : State E) : Prop :=
  ∀ f, Q (P.a f) (P.b f) (P.c f) ψ = 0

noncomputable def weight (P : Patch V E F) (ψ : State E) : ℝ :=
  ∑ f, faceWeight (P.a f) (P.b f) (P.c f) ψ

theorem gram (P : Patch V E F) (ψ : State E) : bra ψ (K P ψ) = (weight P ψ : ℂ) := by
  rw [K,LinearMap.sum_apply,map_sum,weight,cast_sum]
  exact sum_congr rfl (fun f _ => local_square _ _ _ _)

theorem weight_nonneg (P : Patch V E F) (ψ : State E) : 0 ≤ weight P ψ :=
  sum_nonneg fun _ _ => face_nonneg _ _ _ _

theorem weight_zero {P : Patch V E F} (h : weight P ψ = 0) : Cancels P ψ := by
  intro f
  have z := (sum_eq_zero_iff_of_nonneg
    (s := (univ : Finset F)) (fun g _ => face_nonneg (P.a g) (P.b g) (P.c g) ψ)).mp h f (mem_univ f)
  apply (mass_zero _).mp
  linarith [local_bound (P.a f) (P.b f) (P.c f) ψ, mass_nonneg (Q (P.a f) (P.b f) (P.c f) ψ)]

omit [Fintype E] in
theorem cancels_kernel {P : Patch V E F} (h : Cancels P ψ) : K P ψ = 0 := by
  rw [K,LinearMap.sum_apply]
  exact sum_eq_zero (fun f _ => local_zero (P.dab f) (P.dbc f) (P.dca f) (h f))

theorem kernel_weight {P : Patch V E F} (h : K P ψ = 0) : weight P ψ = 0 := by
  apply Complex.ofReal_injective
  rw [← gram, h,map_zero,Complex.ofReal_zero]

theorem kernel_iff (P : Patch V E F) (ψ : State E) : K P ψ = 0 ↔ Cancels P ψ :=
  ⟨fun h => weight_zero (kernel_weight h), cancels_kernel⟩

/-- Unnormalized expectation of the physical Hamiltonian above the
polarized value. The Gram calculation also proves its imaginary part zero. -/
noncomputable def energy (P : Patch V E F) (J : ℝ) (ψ : State E) : ℝ :=
  (bra ψ (relative P J ψ)).re

theorem expectation (P : Patch V E F) (J : ℝ) (ψ : State E) :
    bra ψ (relative P J ψ) = ((J * weight P ψ : ℝ) : ℂ) := by
  rw [shift_identity,LinearMap.smul_apply,map_smul,smul_eq_mul,gram,Complex.ofReal_mul]

theorem energy_formula (P : Patch V E F) (J : ℝ) (ψ : State E) :
    energy P J ψ = J * weight P ψ := by rw [energy,expectation,Complex.ofReal_re]

theorem energy_nonneg (P : Patch V E F) {J : ℝ} (hJ : 0 ≤ J) (ψ : State E) :
    0 ≤ energy P J ψ := by rw [energy_formula]; exact mul_nonneg hJ (weight_nonneg P ψ)

theorem energy_zero_iff (P : Patch V E F) {J : ℝ} (hJ : 0 < J) (ψ : State E) :
    energy P J ψ = 0 ↔ K P ψ = 0 := by
  rw [energy_formula, mul_eq_zero]
  exact ⟨fun h => cancels_kernel (weight_zero (h.resolve_left hJ.ne')), fun h => .inr (kernel_weight h)⟩

end Kagome.Spin
