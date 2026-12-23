import Kagome.Plateau.Cycle
import Mathlib.Tactic.Module

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Coordinate operators for a spin half in the down-spin subset basis. -/
variable {E : Type} [DecidableEq E]

noncomputable def raise (i : E) : Operator E where
  toFun ψ := eraseRow i ψ
  map_add' x y := by ext w : 1; simp [eraseRow]; split <;> simp
  map_smul' r x := by ext w : 1; simp [eraseRow]

noncomputable def lower (i : E) : Operator E where
  toFun ψ w := if i ∈ w then ψ (w.erase i) else 0
  map_add' x y := by ext w : 1; simp; split <;> simp
  map_smul' r x := by ext w : 1; simp

noncomputable def num (i : E) : Operator E := lower i * raise i
noncomputable def spinZ (i : E) : Operator E := (1/2:ℂ) • (1 : Operator E) - num i

theorem raise_apply (i : E) (ψ : Vec E) (w : Finset E) :
    raise i ψ w = if i ∈ w then 0 else ψ (insert i w) := rfl

theorem lower_apply (i : E) (ψ : Vec E) (w : Finset E) :
    lower i ψ w = if i ∈ w then ψ (w.erase i) else 0 := rfl

theorem num_apply (i : E) (ψ : Vec E) (w : Finset E) :
    num i ψ w = if i ∈ w then ψ w else 0 := by
  rw [num,Module.End.mul_apply,lower_apply,raise_apply,if_neg (notMem_erase _ _)]
  split
  · rename_i m; rw [insert_erase m]
  rfl

theorem z_apply (i : E) (ψ : Vec E) (w : Finset E) :
    spinZ i ψ w = (1/2:ℂ) * ψ w - if i ∈ w then ψ w else 0 := by
  rw [spinZ,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,num_apply]

noncomputable def bond (i j : E) : Operator E :=
  (1/2:ℂ) • (lower i * raise j + lower j * raise i) + spinZ i * spinZ j

theorem hopping (i j : E) : Preserves (lower i * raise j) := by
  intro k ψ hk w hw
  rw [Module.End.mul_apply,lower_apply,raise_apply]
  split_ifs with hi hj
  · rfl
  · apply hk
    rw [card_insert_of_notMem hj,card_erase_add_one hi]
    exact hw
  rfl

theorem z_preserves (i : E) : Preserves (spinZ i) := by
  intro k ψ h w hw
  simp only [z_apply,h w hw,ite_self,mul_zero,sub_zero]

omit [DecidableEq E] in
theorem add_pres {A B : Operator E} (a : Preserves A) (b : Preserves B) :
    Preserves (A+B) := by
  intro k ψ h w hw
  simp only [LinearMap.add_apply,Pi.add_apply,a h w hw,b h w hw,add_zero]

omit [DecidableEq E] in
theorem sub_pres {A B : Operator E} (a : Preserves A) (b : Preserves B) :
    Preserves (A-B) := by
  intro k ψ h w hw
  simp only [LinearMap.sub_apply,Pi.sub_apply,a h w hw,b h w hw,sub_zero]

omit [DecidableEq E] in
theorem scale_pres (r : ℂ) {A : Operator E} (a : Preserves A) :
    Preserves (r • A) := by
  intro k ψ h w hw
  rw [LinearMap.smul_apply,Pi.smul_apply,a h w hw,smul_zero]

omit [DecidableEq E] in
theorem sum_pres {I : Type} [Fintype I] (A : I → Operator E) (h : ∀ i, Preserves (A i)) :
    Preserves (∑ i, A i) := by
  intro k ψ hk w hw
  rw [LinearMap.sum_apply,sum_apply]
  exact sum_eq_zero fun i _ => h i hk w hw

theorem bond_preserves (i j : E) : Preserves (bond i j) := by
  refine add_pres (scale_pres _ (add_pres (hopping i j) (hopping j i))) ?_
  intro k ψ h
  exact z_preserves i (z_preserves j h)

end Kagome.Plateau
