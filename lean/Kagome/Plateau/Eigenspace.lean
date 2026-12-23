import Kagome.Plateau.Pinning

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Every variational minimizer in the interval is a physical eigenvector.
The proof identifies the whole ground space with the q-sector kernel,
without any assertion about the dimension of that kernel. -/
variable {E : Type} [DecidableEq E] [Fintype E] (i j k : E) {ψ : Vec E}

theorem no_pair (h : form (num i * num j) ψ = 0) (w : Finset E)
    (hi : i ∈ w) (hj : j ∈ w) : ψ w = 0 := by
  rw [form,Complex.re_sum] at h
  have eq := all_zero univ _ (fun s _ => ?_) h w (mem_univ _)
  · rw [Module.End.mul_apply,num_apply,num_apply,if_pos hi,if_pos hj,
      Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re] at eq
    exact Complex.normSq_eq_zero.mp eq
  · rw [Module.End.mul_apply,num_apply,num_apply]
    split_ifs
    · rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    all_goals simp

theorem detect (h : form (penalty i j k) ψ = 0) : TripleOK ψ i j k := by
  rw [penalty,form_add,form_add,form_add,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    form_smul,gram3] at h
  have a := pair_nonneg i j ψ
  have b := pair_nonneg j k ψ
  have c := pair_nonneg k i ψ
  have r : raise3 i j k ψ = 0 := by
    by_contra n
    linarith only [h,a,b,c,size_pos n]
  have z : size (raise3 i j k ψ) = 0 := by simp [r,size]
  exact ⟨fun w => congrFun r w,no_pair i j (by linarith only [h,a,b,c,z]),
    no_pair j k (by linarith only [h,a,b,c,z]),no_pair k i (by linarith only [h,a,b,c,z])⟩

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T)
  (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1) (a : Color3)
  {c J h : ℝ} (floor : Floor u v c) (pos : 0 < J)
  (lo : (3-c)*J < h) (hi : h < 3*J)

theorem ker_of_zero {φ : Vec (Spins T)} (zero : form (K u v) φ = 0) :
    K u v φ = 0 := by
  rw [K,form_sum] at zero
  rw [K,LinearMap.sum_apply]
  apply sum_eq_zero
  intro f hf
  exact triple_zero _ _ _ (detect _ _ _
    (all_zero univ _ (fun _ _ => penalty_nonneg _ _ _ φ) zero f hf))

include hu hv floor pos lo hi

theorem ground_kernel (φ : Vec (Spins T)) :
    Ground (H u v J h) φ ↔ size φ = 1 ∧ Pure (filling T) φ ∧ K u v φ = 0 := by
  rw [exact_minimum u v floor pos lo hi χ hu hv]
  constructor
  · rintro ⟨n,eq,p⟩
    have d := cost u v p n J h
    rw [eq,sub_self,sub_self,mul_zero,sub_zero] at d
    exact ⟨n,p,ker_of_zero u v ((mul_eq_zero.mp d.symm).resolve_left pos.ne')⟩
  · rintro ⟨n,p,z⟩
    exact ⟨n,by rw [form_eigen (eval_at u v p z J h),n,mul_one],p⟩

theorem ground_eigen {φ : Vec (Spins T)} (g : Ground (H u v J h) φ) :
    H u v J h φ = (reference T J h : ℂ) • φ := by
  obtain ⟨_,p,z⟩ := (ground_kernel u v χ hu hv floor pos lo hi φ).mp g
  exact eval_at u v p z J h

end Kagome.Plateau
