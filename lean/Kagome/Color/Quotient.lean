import Kagome.Color.Assignment
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Specialization with exactly the manuscript input: a finite quotient
of ℤ² by a color-preserving subgroup. -/
set_option autoImplicit false
namespace Kagome.Color.Lattice
open Finset Kagome.Projection.Periodic

abbrev Plane := ℤ × ℤ

variable (Λ : AddSubgroup Plane)

def preserves : Prop := ∀ z ∈ Λ, (3 : ℤ) ∣ z.1 - z.2

def east : Plane ⧸ Λ := QuotientAddGroup.mk' Λ (1,0)
def north : Plane ⧸ Λ := QuotientAddGroup.mk' Λ (0,1)

theorem lift (a b : ℤ) :
    a • east Λ + b • north Λ = QuotientAddGroup.mk' Λ (a,b) := by
  rw [east,north,← map_zsmul,← map_zsmul,← map_add]
  congr 1
  ext <;> simp

theorem generated : Generated (east Λ) (north Λ) := by
  intro x
  obtain ⟨⟨a,b⟩,rfl⟩ := QuotientAddGroup.mk'_surjective Λ x
  exact ⟨a,b,(lift Λ a b).symm⟩

theorem compatible : Compatible (east Λ) (north Λ) ↔ preserves Λ := by
  unfold Compatible preserves
  simp only [lift,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,Prod.forall]

noncomputable def coloring (h : preserves Λ) : Paint (east Λ) (north Λ) :=
  paint (generated Λ) ((compatible Λ).mpr h)

theorem formula (h : preserves Λ) (a b : ℤ) :
    (coloring Λ h).hue (QuotientAddGroup.mk' Λ (a,b)) = (a : Hue) - b := by
  rw [← lift,hue_lift]

variable [Fintype (Plane ⧸ Λ)] [DecidableEq (Plane ⧸ Λ)] (h : preserves Λ)

/-- q is the actual center count divided by three. The cast to integers
precedes subtraction, even above close packing. -/
theorem torus_deficit (w : Finset (Site (Plane ⧸ Λ))) :
    (∑ x, signed (coloring Λ h) w x) =
      6 * ((((Fintype.card (Plane ⧸ Λ)) / 3 : ℕ) : ℤ) - (w.card : ℤ)) :=
  signed_balance _ _

theorem excess (w : Finset (Site (Plane ⧸ Λ))) {j : ℕ}
    (k : w.card = packing (Plane ⧸ Λ) + j) :
    (∑ x, signed (coloring Λ h) w x) = -6 * (j : ℤ) := by
  rw [signed_balance,k]
  omega

end Kagome.Color.Lattice
