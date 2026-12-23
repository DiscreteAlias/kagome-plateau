import Kagome.Projection.Periodic

/-! All translates of a fixed embedded rectangle. A translation is a
permutation. There are exactly m*n local triangles of each orientation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Projection.Periodic
open Kagome.Spin Kagome.Disk Kagome.Span.Grid Finset

variable {T : Type} [AddCommGroup T] [Fintype T] (u v : T)

theorem sum_shift {D : Type} [AddCommMonoid D] (d : T) (f : T → D) :
    ∑ x, f (x + d) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight d) f

theorem torus_twice (z : Site T → Op (Site T)) :
    (∑ a, (z ((torus u v).a a) + z ((torus u v).b a) + z ((torus u v).c a))) =
      (2 : ℂ) • ∑ e, z e := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change (∑ x, (z (.inl (x+v)) + z (.inr (.inl (x+u))) + z (.inr (.inr x)) +
    (z (.inl x) + z (.inr (.inr x)) + z (.inr (.inl x))))) = _
  simp only [sum_add_distrib,Site,Fintype.sum_sum_type]
  rw [sum_shift v (fun x => z (.inl x)),sum_shift u (fun x => z (.inr (.inl x)))]
  module

variable [DecidableEq T]

theorem torus_field (J : ℝ) : uniformH (torus u v) J = H (torus u v) J := by
  rw [uniformH,H]
  simp only [fieldFace,sum_sub_distrib,← Finset.smul_sum,torus_twice]
  module

theorem torus_shift (J : ℝ) (ψ : State (Site T)) :
    (bra ψ (uniformH (torus u v) J ψ - (pol (Face T) J : ℂ) • ψ)).re =
      J * weight (torus u v) ψ := by
  rw [torus_field]
  exact energy_formula _ _ _

variable {u v} {m n : ℕ} (fit : Fits u v m n) (d : T)

def translates (x : T) : Chart (grid m n) (torus u v) := chart fit (x + d)

theorem orientation_count (a : Face T) (f : Triangle m n) :
    (∑ x, if (translates fit d x).face f = a then (1 : ℝ) else 0) =
      if f.2 = a.2 then 1 else 0 := by
  change (∑ x, if faces fit (x+d) f = a then (1 : ℝ) else 0) = _
  simp_rw [face_apply,add_assoc]
  rw [sum_shift (d + offset u v f.1.1.val f.1.2.val)
    (fun x => if (x,f.2) = a then (1 : ℝ) else 0)]
  obtain ⟨y,b⟩ := a
  by_cases h : f.2 = b <;> simp [h]

theorem exact_overlap (a : Face T) :
    (∑ x, occurs (translates fit d x) a) = (m : ℝ) * n := by
  unfold occurs
  rw [sum_comm]
  simp_rw [orientation_count]
  rw [Fintype.sum_prod_type]
  simp

theorem translate_overlap : Overlap (translates fit d) ((m : ℝ) * n) :=
  fun a => (exact_overlap fit d a).le

/-- The sum of all selected energies also has this exact multiplicity. -/
theorem total_cost (ψ : State (Site T)) :
    (∑ x, cost (translates fit d x).site ψ (grid m n)) =
      (m : ℝ) * n * weight (torus u v) ψ := by
  rw [sum_congr rfl (fun x _ => chart_cost (translates fit d x) ψ)]
  rw [sum_comm]
  simp_rw [← sum_mul,exact_overlap]
  exact (mul_sum _ _ _).symm

end Kagome.Projection.Periodic
