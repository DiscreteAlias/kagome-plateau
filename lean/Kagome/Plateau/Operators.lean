import Kagome.Plateau.Pinning
import Kagome.Projection.Translate

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Exact dictionary between the coordinate model and the Pauli operators.
There is no rescaling of the exchange or the field. -/
open Kagome.Projection.Periodic

variable {E : Type} [DecidableEq E]

theorem same_num (i : E) : num i = Spin.number i := Spin.lower_raise _

theorem same_z (i : E) : spinZ i = Spin.sz i := by rw [spinZ,same_num]; rfl

theorem same_bond {i j : E} (ne : i ≠ j) : bond i j = Spin.exchange i j := by
  rw [bond_expansion,Spin.exchange_expand ne,same_num,same_num,
    add_comm (Spin.lower j * Spin.raise i)]
  change (1/2:ℂ) • (Spin.lower i * Spin.raise j + Spin.lower j * Spin.raise i) + _ = _
  abel

theorem same_triangle (i j k : E) : penalty i j k = Spin.localK i j k := by
  rw [penalty,same_num,same_num,same_num,Spin.localK]
  simp only [add_assoc]
  rfl

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T)

omit [AddCommGroup T] in
theorem same_moment : moment (Spins T) = ∑ i : Site T, Spin.sz i :=
  sum_congr rfl fun _ _ => same_z _

theorem same_K : K u v = Spin.K (torus u v) := by
  unfold K Spin.K
  apply sum_congr rfl
  intro f _
  exact same_triangle (first v f) (second u f) (third f)

theorem same_exchange : exchangeSum u v =
    ∑ f : Face T, (Spin.exchange ((torus u v).a f) ((torus u v).b f)
      + Spin.exchange ((torus u v).b f) ((torus u v).c f)
      + Spin.exchange ((torus u v).c f) ((torus u v).a f)) := by
  apply sum_congr rfl
  intro f _
  obtain ⟨ij,jk,ki⟩ := all_different u v f
  rw [bonds3,same_bond ij,same_bond jk,same_bond ki]
  rfl

theorem same_H (J : ℝ) : H u v J (3*J) = Spin.uniformH (torus u v) J := by
  rw [H,same_exchange,same_moment,Spin.uniformH]
  push_cast
  module

theorem same_weight (ψ : Vec (Spins T)) :
    form (K u v) ψ = Spin.weight (torus u v) ψ := by
  rw [same_K]
  exact congrArg Complex.re (Spin.gram (torus u v) ψ)

end Kagome.Plateau
