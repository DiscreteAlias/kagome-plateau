import Kagome.Variational.Integer

/-! Endpoints of the reduction. Certificate is an explicit *hypothesis*.
No Python output or byte-vector digest is treated as a Lean proof. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Finset

/-- Exactly three finite sums for the same integer amplitude function. -/
def Certificate (D T P : ℤ) : Prop :=
  ∃ c : Coeff, intD c = D ∧ intT c = T ∧ intP c = P

noncomputable def quotient (Δ : ℝ) (D T P : ℤ) : ℝ :=
  (5 * (D:ℝ) + T + Δ * P) / D

theorem certificate_block {D T P : ℤ} (pos : 0 < D) (cert : Certificate D T P)
    (Δ : ℝ) (n : ℕ) (x : Sq (side n)) :
    Attains (ex (side n)) (ey (side n)) Δ (block (ex (side n)) (ey (side n)) x)
      5 (quotient Δ D T P) := by
  obtain ⟨c,rfl,rfl,rfl⟩ := cert
  have h : 0 < weightD patch29 (vector5 c) := by rw [int_mass]; exact_mod_cast pos
  have e := one_block x Δ (by unfold side; omega) (vector_on c) (vector_sector c) h
  rw [int_mass,int_energy,← add_assoc] at e
  exact e

theorem both_widths {D T P : ℤ} (pos : 0 < D) (cert : Certificate D T P)
    {Δ : ℝ} (range : -(1/2) ≤ Δ) (n : ℕ) :
    max (finiteWidth n Δ) (bulkWidth Δ) ≤ quotient Δ D T P :=
  max_le (finite_bound n range (certificate_block pos cert Δ n 0))
    (bulk_bound range (fun l _ x _ => certificate_block pos cert Δ l x))

/-- Conditional on the finite integer calculation for the original
Heisenberg vector. The strict decimal comparison is exact. -/
theorem heisenberg_if (cert : Certificate 24209798462 (-117005909084) 1037375469)
    (n : ℕ) :
    max (finiteWidth n 1) (bulkWidth 1) ≤ 5080458695 / 24209798462 ∧
      (5080458695:ℝ) / 24209798462 < 210/1000 := by
  constructor
  · exact (both_widths (by norm_num) cert (Δ:=1) (by norm_num) n).trans_eq
      (by norm_num [quotient])
  · norm_num

/-- Conditional on the finite integer calculation for the original
no-pair vector. The zero pair weight removes all Δ dependence. -/
theorem xxz_if (cert : Certificate 19423135533 (-91148538298) 0)
    {Δ : ℝ} (range : -(1/2) < Δ) (n : ℕ) :
    max (finiteWidth n Δ) (bulkWidth Δ) ≤ 5967139367 / 19423135533 ∧
      (5967139367:ℝ) / 19423135533 < 308/1000 := by
  constructor
  · exact (both_widths (by norm_num) cert range.le n).trans_eq (by norm_num [quotient])
  · norm_num

end Kagome.Variational
