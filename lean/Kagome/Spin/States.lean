import Kagome.Spin.Rows
import Mathlib.Data.Real.Sqrt

/-! The all-up eigenvalue, the number operator, and normalization in the
physical basis. The norm counts each subset exactly once. -/
set_option autoImplicit false
namespace Kagome.Spin
open Finset Kagome.Disk

variable {E V F : Type} [DecidableEq E]

noncomputable def ket (s : Finset E) : State E :=
  fun t => if t = s then 1 else 0

theorem ket_at (s : Finset E) : ket s s = 1 := if_pos rfl

theorem vacuum_cancels (P : Patch V E F) : Cancels P (ket ∅) := by
  intro f
  funext s
  simp [Q,raise_apply,ket]

variable [Fintype E]

theorem ket_mass (s : Finset E) : mass (ket s) = 1 := by
  unfold mass
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · simp [ket_at]
  · intro t _ ne
    simp [ket,ne]

noncomputable def flips : Op E := ∑ e, number e

theorem flips_apply (ψ : State E) (s : Finset E) :
    flips ψ s = (s.card : ℂ) * ψ s := by
  rw [flips,LinearMap.sum_apply,Finset.sum_apply]
  simp only [number_apply,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

theorem sector_number (k : ℕ) (ψ : State E) :
    Sector k ψ ↔ flips ψ = (k : ℂ) • ψ := by
  constructor
  · intro h
    funext s
    rw [flips_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hs : s.card = k
    · rw [hs]
    · rw [h s hs,mul_zero,mul_zero]
  · intro h s hs
    have val := congrFun h s
    rw [flips_apply,Pi.smul_apply,smul_eq_mul] at val
    have ne : (s.card : ℂ) ≠ (k : ℂ) := by exact_mod_cast hs
    exact (mul_eq_zero.mp (show ((s.card : ℂ) - k) * ψ s = 0 by
      rw [sub_mul,val,sub_self])).resolve_left (sub_ne_zero.mpr ne)

theorem prob_iff (x : ℂ) : 0 < Complex.normSq x ↔ x ≠ 0 :=
  ⟨fun h z => (ne_of_gt h) (Complex.normSq_eq_zero.mpr z),
   fun h => lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp h))⟩

omit [DecidableEq E] in
theorem rescale {ψ : State E} {s : Finset E} (nz : ψ s ≠ 0) :
    ∃ c : ℂ, mass (c • ψ) = 1 ∧ 0 < Complex.normSq ((c • ψ) s) := by
  have nonzero : ψ ≠ 0 := fun h => nz (congrFun h s)
  have pos : 0 < mass ψ :=
    lt_of_le_of_ne (mass_nonneg _) (Ne.symm (mt (mass_zero ψ).mp nonzero))
  let r := (Real.sqrt (mass ψ))⁻¹
  have rn : r ≠ 0 := inv_ne_zero (Real.sqrt_pos_of_pos pos).ne'
  refine ⟨(r : ℂ),?_,(prob_iff _).mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr rn) nz)⟩
  rw [mass_scale,Complex.normSq_ofReal]
  unfold r
  rw [← mul_inv,Real.mul_self_sqrt pos.le,inv_mul_cancel₀ pos.ne']

variable [Fintype F]

omit [Fintype E] in
theorem pol_eigen (P : Patch V E F) (J : ℝ) :
    H P J (ket ∅) = (pol F J : ℂ) • ket ∅ := by
  rw [atPol_iff,shift_identity,LinearMap.smul_apply,cancels_kernel (vacuum_cancels P),smul_zero]

theorem normalize_kernel (P : Patch V E F) {s : Finset E} {ψ : State E}
    (h : K P ψ = 0) (nz : ψ s ≠ 0) :
    ∃ φ : State E, mass φ = 1 ∧ Sector s.card φ ∧ K P φ = 0 ∧ 0 < Complex.normSq (φ s) := by
  have hv : project s.card ψ s ≠ 0 := by simpa [project_apply] using nz
  obtain ⟨c,un,good⟩ := rescale hv
  refine ⟨_,un,?_,?_,good⟩
  · intro t ht
    rw [Pi.smul_apply, project_sector _ _ _ ht,smul_zero]
  · rw [map_smul,kernel_project P h,smul_zero]

end Kagome.Spin
