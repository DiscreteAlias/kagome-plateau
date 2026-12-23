import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! A down-spin set indexes each computational basis vector. Operators act
on amplitudes, so a raising operator reads the amplitude with a down spin
inserted. All sites, including those on the rim, use the same two levels. -/
set_option autoImplicit false
namespace Kagome.Spin
open Finset

abbrev State (E : Type) := Finset E → ℂ
abbrev Op (E : Type) := Module.End ℂ (State E)

variable {E : Type} [DecidableEq E]

noncomputable def raise (e : E) : Op E where
  toFun ψ s := if e ∈ s then 0 else ψ (insert e s)
  map_add' ψ φ := by funext s; by_cases h : e ∈ s <;> simp [h]
  map_smul' c ψ := by funext s; by_cases h : e ∈ s <;> simp [h]

noncomputable def lower (e : E) : Op E where
  toFun ψ s := if e ∈ s then ψ (s.erase e) else 0
  map_add' ψ φ := by funext s; by_cases h : e ∈ s <;> simp [h]
  map_smul' c ψ := by funext s; by_cases h : e ∈ s <;> simp [h]

noncomputable def number (e : E) : Op E where
  toFun ψ s := if e ∈ s then ψ s else 0
  map_add' ψ φ := by funext s; by_cases h : e ∈ s <;> simp [h]
  map_smul' c ψ := by funext s; by_cases h : e ∈ s <;> simp [h]

noncomputable def sx (e : E) : Op E := (1/2 : ℂ) • (raise e + lower e)
noncomputable def sy (e : E) : Op E := (-Complex.I/2) • (raise e - lower e)
noncomputable def sz (e : E) : Op E := (1/2 : ℂ) • (1 : Op E) - number e

theorem raise_apply (e : E) (ψ : State E) (s : Finset E) :
    raise e ψ s = if e ∈ s then 0 else ψ (insert e s) := rfl

theorem lower_apply (e : E) (ψ : State E) (s : Finset E) :
    lower e ψ s = if e ∈ s then ψ (s.erase e) else 0 := rfl

theorem number_apply (e : E) (ψ : State E) (s : Finset E) :
    number e ψ s = if e ∈ s then ψ s else 0 := rfl

theorem sz_apply (e : E) (ψ : State E) (s : Finset E) :
    sz e ψ s = (if e ∈ s then (-1/2 : ℂ) else 1/2) * ψ s := by
  change 1 / 2 * ψ s - number e ψ s = _
  rw [number_apply]
  split <;> ring

theorem lower_raise (e : E) : lower e * raise e = number e := by
  ext ψ s
  change lower e (raise e ψ) s = _
  by_cases h : e ∈ s <;> simp [lower_apply,raise_apply,number_apply,h]

theorem raise_lower (e : E) : raise e * lower e = 1 - number e := by
  ext ψ s
  change raise e (lower e ψ) s = ψ s - number e ψ s
  by_cases h : e ∈ s <;> simp [lower_apply,raise_apply,number_apply,h]

theorem raise_twice (e : E) (ψ : State E) : raise e (raise e ψ) = 0 := by
  funext s
  simp [raise_apply]

theorem raises_commute (e d : E) (ψ : State E) :
    raise e (raise d ψ) = raise d (raise e ψ) := by
  by_cases h : e = d
  · rw [h]
  funext s
  simp only [raise_apply,mem_insert,h,Ne.symm h,false_or,insert_comm e d s]
  split_ifs <;> rfl

theorem other_site {e d : E} (ne : e ≠ d) : raise e * lower d = lower d * raise e := by
  ext ψ s
  change raise e (lower d ψ) s = lower d (raise e ψ) s
  simp only [raise_apply,lower_apply,mem_insert,mem_erase,ne.symm,false_or,ne_eq,ne,not_false_eq_true,
    true_and,erase_insert_of_ne ne]
  split_ifs <;> rfl

theorem number_idem (e : E) : number e * number e = number e := by
  ext ψ s
  change number e (number e ψ) s = _
  by_cases h : e ∈ s <;> simp [number_apply,h]

theorem numbers_commute (e d : E) : number e * number d = number d * number e := by
  ext ψ s
  change number e (number d ψ) s = number d (number e ψ) s
  simp only [number_apply]
  split_ifs <;> rfl

theorem xy_identity (e d : E) :
    sx e * sx d + sy e * sy d =
      (1/2 : ℂ) • (raise e * lower d + lower e * raise d) := by
  unfold sx sy
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [show (-Complex.I / 2) * (-Complex.I / 2) = -1/4 by
    linear_combination (1/4 : ℂ) * Complex.I_mul_I]
  simp only [add_mul,mul_add,sub_mul,mul_sub]
  module

end Kagome.Spin
