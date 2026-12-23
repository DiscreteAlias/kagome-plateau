import Kagome.Plateau.Forms

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Turn fixed-sector comparisons into a variational statement for every
complex vector, including superpositions across the minimizing sector. -/
variable {E : Type} [Fintype E]

def Ground (A : Operator E) (ψ : Vec E) : Prop :=
  size ψ = 1 ∧ ∀ φ : Vec E, size φ = 1 → form A ψ ≤ form A φ

def SectorBounds (A : Operator E) (q : ℕ) (e : ℝ) : Prop :=
  ∀ k : ℕ, ∀ ψ : Vec E, Pure k ψ → size ψ = 1 →
    e ≤ form A ψ ∧ (form A ψ = e → k = q)

variable {A : Operator E} {q : ℕ} {e : ℝ}

theorem unnormalized (bound : SectorBounds A q e) {k : ℕ} {ψ : Vec E} (hk : Pure k ψ) :
    0 ≤ form A ψ - e * size ψ ∧ (form A ψ - e * size ψ = 0 → k ≠ q → ψ = 0) := by
  by_cases z : ψ = 0
  · subst ψ
    simp [form,size]
  have pos := size_pos z
  have h := bound k _ (pure_scale hk (unitFactor ψ)) (normalized z)
  rw [form_scale,factor_size z,inv_mul_eq_div,le_div_iff₀ pos,div_eq_iff pos.ne'] at h
  exact ⟨sub_nonneg.mpr h.1,fun zero ne => (ne (h.2 (sub_eq_zero.mp zero))).elim⟩

theorem full_space (pres : Preserves A) (bound : SectorBounds A q e) (ψ : Vec E) :
    e * size ψ ≤ form A ψ ∧ (form A ψ = e * size ψ → Pure q ψ) := by
  let d := fun k => form A (piece ψ k) - e * size (piece ψ k)
  have pos (k : ℕ) (_ : k ∈ levels E) : 0 ≤ d k :=
    (unnormalized bound (pure_piece ψ k)).1
  have split : ∑ k ∈ levels E, d k = form A ψ - e * size ψ := by
    unfold d
    rw [sum_sub_distrib,form_split pres,← mul_sum,size_split]
  constructor
  · exact sub_nonneg.mp ((sum_nonneg pos).trans_eq split)
  · intro eq
    have vanish := all_zero (levels E) d pos (split.trans (sub_eq_zero.mpr eq))
    exact agree_piece ψ q fun k h =>
      (unnormalized bound (pure_piece ψ k)).2 (vanish k h)

theorem ground_iff (pres : Preserves A) (bound : SectorBounds A q e)
    {witness : Vec E} (unit : size witness = 1) (hit : form A witness = e) (ψ : Vec E) :
    Ground A ψ ↔ size ψ = 1 ∧ form A ψ = e ∧ Pure q ψ := by
  have lower (φ : Vec E) (n : size φ = 1) : e ≤ form A φ := by
    simpa only [n,mul_one] using (full_space pres bound φ).1
  constructor
  · rintro ⟨n,best⟩
    have eq := le_antisymm ((best _ unit).trans_eq hit) (lower _ n)
    exact ⟨n,eq,(full_space pres bound _).2 (by rw [n,mul_one,eq])⟩
  · rintro ⟨n,eq,_⟩
    exact ⟨n,fun φ h => eq.le.trans (lower _ h)⟩

theorem form_add (A B : Operator E) (ψ : Vec E) :
    form (A + B) ψ = form A ψ + form B ψ := by
  simp only [form,LinearMap.add_apply,Pi.add_apply,mul_add,sum_add_distrib,Complex.add_re]

theorem form_sub (A B : Operator E) (ψ : Vec E) :
    form (A - B) ψ = form A ψ - form B ψ := by
  simp only [form,LinearMap.sub_apply,Pi.sub_apply,mul_sub,sum_sub_distrib,Complex.sub_re]

theorem form_smul (A : Operator E) (r : ℝ) (ψ : Vec E) :
    form ((r:ℂ) • A) ψ = r * form A ψ := by
  simp only [form,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
    mul_left_comm (star _) (r:ℂ),← mul_sum,Complex.re_ofReal_mul]

theorem form_offset (A : Operator E) (ψ : Vec E) (r : ℝ) :
    (∑ w, star (ψ w) * (A ψ - (r:ℂ) • ψ) w).re = form A ψ - r * size ψ := by
  have e : (((r:ℂ) • (1 : Operator E)) ψ) = (r:ℂ) • ψ := rfl
  exact (form_sub A ((r:ℂ) • (1 : Operator E)) ψ).trans
    (congrArg (form A ψ - ·) (form_eigen e))

end Kagome.Plateau
