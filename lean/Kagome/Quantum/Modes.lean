import Kagome.Spin.Kernel
import Kagome.Projection.Bonds
import Kagome.Color.Stars
import Kagome.Triangle

/-! Read the three spin choices on one up triangle in cyclic order.
The full squared row is part of the positive Hamiltonian form. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Triangle
variable {T : Type}

/-- Enumerate a three-site up face starting at its specified side. -/
def side (e : T ⊕ T ⊕ T) (k : Fin 3) : T ⊕ T ⊕ T :=
  match e with
  | .inl x => if k = 0 then .inl x else if k = 1 then .inr (.inl x) else .inr (.inr x)
  | .inr (.inl x) => if k = 0 then .inr (.inl x) else if k = 1 then .inr (.inr x) else .inl x
  | .inr (.inr x) => if k = 0 then .inr (.inr x) else if k = 1 then .inl x else .inr (.inl x)

theorem side_zero (e : T ⊕ T ⊕ T) : side e 0 = e := by
  rcases e with x | x | x <;> rfl

theorem side_inj (e : T ⊕ T ⊕ T) : Function.Injective (side e) := by
  have cases3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  intro i j
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    rcases e with x|x|x <;> simp [side]

theorem side_up (e : Site T) (k : Fin 3) : up (side e k) = up e := by
  rcases e with x|x|x <;> simp only [side] <;> split_ifs <;> rfl

variable [DecidableEq T]

noncomputable def row (ψ : State (Site T)) (z : T) (s : Finset (Site T)) : ℝ :=
  Complex.normSq (Q (horizontal z) (diagonal z) (vertical z) ψ s) / 2

theorem row_pos (ψ : State (Site T)) (z : T) (s : Finset (Site T)) :
    0 ≤ row ψ z s := div_nonneg (Complex.normSq_nonneg _) (by norm_num)

theorem row_formula (ψ : State (Site T)) (e : Site T) (s : Finset (Site T))
    (empty : ∀ d, up d = up e → d ∉ s) :
    row ψ (up e) s = Complex.normSq (ψ (insert (side e 0) s) +
      ψ (insert (side e 1) s) + ψ (insert (side e 2) s)) / 2 := by
  have h := empty (horizontal (up e)) rfl
  have v := empty (vertical (up e)) rfl
  have d := empty (diagonal (up e)) rfl
  rw [row]
  simp only [Q,LinearMap.add_apply,Pi.add_apply,raise,LinearMap.coe_mk,AddHom.coe_mk,
    if_neg h,if_neg v,if_neg d]
  congr 2
  rcases e with x|x|x <;> simp [side,up,horizontal,vertical,diagonal] <;> ac_rfl

variable [Fintype T] [AddCommGroup T]

theorem rows_le (u v : T) (ψ : State (Site T)) :
    (∑ z, ∑ s, row ψ z s) ≤ Kagome.Spin.weight (torus u v) ψ := by
  rw [Kagome.Spin.weight,Fintype.sum_prod_type]
  apply sum_le_sum
  intro z _
  rw [Fintype.sum_bool]
  apply le_add_of_nonneg_of_le (face_nonneg _ _ _ _)
  simp only [row,← sum_div]
  rw [div_eq_inv_mul,inv_eq_one_div]
  exact local_bound (horizontal z) (diagonal z) (vertical z) ψ

end Kagome.Quantum
