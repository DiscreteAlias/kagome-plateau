import Kagome.Plateau.Sites

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Expand a Heisenberg triangle at half of the uniform saturation field.
Each spin belongs to two triangles. -/
variable {E : Type} [DecidableEq E] (i j k : E)

noncomputable def raise3 := raise i + raise j + raise k
noncomputable def lower3 := lower i + lower j + lower k
noncomputable def bonds3 := bond i j + bond j k + bond k i
noncomputable def sumZ := spinZ i + spinZ j + spinZ k

noncomputable def penalty : Operator E :=
  (1/2:ℂ) • (lower3 i j k * raise3 i j k) +
    (num i * num j + num j * num k + num k * num i)

theorem bond_expansion :
    bond i j = (1/2:ℂ) • (lower i * raise j + lower j * raise i) +
      ((1/4:ℂ) • (1 : Operator E) - (1/2:ℂ) • (num i + num j) + num i * num j) := by
  rw [bond,spinZ,spinZ,sub_mul,mul_sub,mul_sub,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,one_mul,one_mul,mul_one]
  module

theorem triangle_shift :
    bonds3 i j k = penalty i j k + (3/2:ℂ) • sumZ i j k - (3/2:ℂ) • (1 : Operator E) := by
  simp only [bonds3,bond_expansion,penalty,sumZ,spinZ,num,lower3,raise3,add_mul,mul_add]
  module

theorem pair_zero {ψ : Vec E} (off : ∀ w, i ∈ w → j ∈ w → ψ w = 0) :
    (num i * num j) ψ = 0 := by
  funext w
  rw [Module.End.mul_apply,num_apply,num_apply]
  split_ifs with hi hj
  · exact off w hi hj
  · rfl
  · rfl

theorem triple_zero {ψ : Vec E} (h : TripleOK ψ i j k) : penalty i j k ψ = 0 := by
  have r : raise3 i j k ψ = 0 := funext (fun w => h.1 w)
  rw [penalty,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,r,map_zero,
    smul_zero,zero_add,LinearMap.add_apply,LinearMap.add_apply,
    pair_zero i j h.2.1,pair_zero j k h.2.2.1,pair_zero k i h.2.2.2,add_zero,add_zero]

end Kagome.Plateau
