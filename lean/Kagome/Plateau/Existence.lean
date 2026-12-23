import Kagome.Plateau.Minimum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! The variational quantifier over ground states is nonempty, also
when the sample is open and the crystal need no longer minimize. -/
variable {E : Type} [Fintype E]

theorem continuous_size : Continuous (size (E:=E)) := by
  unfold size
  exact continuous_finset_sum _ fun _ _ => Complex.continuous_normSq.comp (continuous_apply _)

theorem continuous_form (A : Operator E) : Continuous (form A) := by
  unfold form
  exact Complex.continuous_re.comp (continuous_finset_sum _ fun w _ =>
    (continuous_apply w).star.mul ((continuous_apply w).comp A.continuous_of_finiteDimensional))

theorem ground_exists (A : Operator E) : ∃ ψ, Ground A ψ := by
  let S := { ψ : Vec E | size ψ = 1 }
  have closed : IsClosed S := isClosed_eq continuous_size continuous_const
  have bounded : S ⊆ Metric.closedBall (0 : Vec E) 1 := by
    intro ψ unit
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro w
    have le : Complex.normSq (ψ w) ≤ 1 :=
      (single_le_sum (f:=fun s => Complex.normSq (ψ s)) (fun _ _ => Complex.normSq_nonneg _)
        (mem_univ w)).trans_eq unit
    rw [Complex.normSq_eq_norm_sq] at le
    nlinarith [norm_nonneg (ψ w)]
  have compact : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset closed bounded
  let x : Vec E := fun _ => 1
  have nz : x ≠ 0 := fun h => one_ne_zero (congrFun h ∅)
  have ne : S.Nonempty := ⟨unitFactor x • x,normalized nz⟩
  obtain ⟨ψ,n,best⟩ := compact.exists_isMinOn ne (continuous_form A).continuousOn
  exact ⟨ψ,n,fun _ h => best h⟩

end Kagome.Plateau
