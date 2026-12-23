import Kagome.Spin.Sites
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The computational basis is orthonormal. All sums run over actual
subsets, once per spin configuration, with no ordering multiplicity. -/
set_option autoImplicit false
namespace Kagome.Spin
open Finset Complex
open scoped ComplexConjugate

variable {E : Type} [Fintype E]

noncomputable def bra (ψ : State E) : State E →ₗ[ℂ] ℂ where
  toFun φ := ∑ s, conj (ψ s) * φ s
  map_add' φ v := by simp [mul_add,sum_add_distrib]
  map_smul' c φ := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

noncomputable def mass (ψ : State E) : ℝ := ∑ s, normSq (ψ s)

theorem cast_sum {ι : Type} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : ℂ) = ∑ i ∈ s, (r i : ℂ) := map_sum ofRealHom r s

theorem bra_self (ψ : State E) : bra ψ ψ = (mass ψ : ℂ) := by
  unfold mass
  rw [cast_sum]
  exact sum_congr rfl (fun _ _ => normSq_eq_conj_mul_self.symm)

theorem bra_add (x y z : State E) : bra (x+y) z = bra x z + bra y z := by
  simp [bra,add_mul,sum_add_distrib]

theorem mass_nonneg (ψ : State E) : 0 ≤ mass ψ :=
  sum_nonneg fun _ _ => normSq_nonneg _

theorem mass_zero (ψ : State E) : mass ψ = 0 ↔ ψ = 0 := by
  unfold mass
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _)]
  simp [funext_iff]

theorem mass_scale (c : ℂ) (ψ : State E) : mass (c • ψ) = normSq c * mass ψ := by
  simp [mass,mul_sum]

variable [DecidableEq E]

theorem adjoint (e : E) (ψ φ : State E) :
    bra ψ (lower e φ) = bra (raise e ψ) φ := by
  change (∑ s, conj (ψ s) * lower e φ s) = ∑ s, conj (raise e ψ s) * φ s
  have left : (∑ s, conj (ψ s) * lower e φ s) =
      ∑ s : Finset E with e ∈ s, conj (ψ s) * φ (s.erase e) := by
    rw [sum_filter]
    simp [lower_apply,mul_ite]
  have right : (∑ s, conj (raise e ψ s) * φ s) =
      ∑ s : Finset E with e ∉ s, conj (ψ (insert e s)) * φ s := by
    rw [sum_filter]
    apply sum_congr rfl
    intro s _
    by_cases h : e ∈ s <;> simp [h,raise_apply]
  rw [left,right]
  apply sum_bij (fun s _ => s.erase e)
  · intro s _
    simp
  · intro s hs t ht eq
    have a := congrArg (insert e) eq
    rwa [insert_erase (mem_filter.mp hs).2,insert_erase (mem_filter.mp ht).2] at a
  · intro t ht
    exact ⟨insert e t,by simp,erase_insert (mem_filter.mp ht).2⟩
  · intro s hs
    rw [insert_erase (mem_filter.mp hs).2]

theorem number_adjoint (e : E) (ψ φ : State E) :
    bra ψ (number e φ) = bra (number e ψ) φ := by
  change (∑ s, conj (ψ s) * number e φ s) = ∑ s, conj (number e ψ s) * φ s
  apply sum_congr rfl
  intro s _
  by_cases h : e ∈ s <;> simp [h,number_apply]

theorem pair_square (e d : E) (ψ : State E) :
    bra ψ ((number e * number d) ψ) = (mass ((number e * number d) ψ) : ℂ) := by
  rw [← bra_self]
  change (∑ s, conj (ψ s) * number e (number d ψ) s) =
    ∑ s, conj (number e (number d ψ) s) * number e (number d ψ) s
  apply sum_congr rfl
  intro s _
  by_cases he : e ∈ s <;> by_cases hd : d ∈ s <;> simp [he,hd,number_apply]

end Kagome.Spin
