import Kagome.Quantum.Ambiguity
import Kagome.Color.Quotient

/-! Combine the physical estimates (P), (D) and (Q) on the same torus.
The final energy is the uniform-field operator relative to polarization. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Color.Bulk
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {u v : T}
  (gen : Generated u v) (compat : Compatible u v)
  (sys : SystoleAtLeast u v (100*radius)) (ψ : State (Site T)) {k : ℕ}

/-- The same constants, square charts and word observables in all three inputs. -/
noncomputable def physical_estimates (gen : Generated u v) (compat : Compatible u v)
    (sys : SystoleAtLeast u v (100*radius)) (hk : Sector k ψ) (unit : mass ψ = 1) :
    Estimates Cover.gamma (packing T) k (weight (torus u v) ψ) :=
  Cover.estimates (paint gen compat) ψ sys hk unit (physical_Q _ ψ gen)

section
include gen compat sys

theorem bulk (hk : Sector k ψ) (unit : mass ψ = 1) :
    0 < rate Cover.gamma ∧ rate Cover.gamma * ((k : ℝ) - packing T) ≤ weight (torus u v) ψ :=
  Cover.energy_if_Q (paint gen compat) sys ψ hk unit (physical_Q _ ψ gen)

theorem one_flip (hk : Sector (packing T + 1) ψ) (unit : mass ψ = 1) :
    6 + meanCount (fun w => Complex.normSq (ψ w)) (F (paint gen compat)) / 2^53 ≤
      2^41 * Cover.gamma * weight (torus u v) ψ :=
  Cover.one_flip_if_Q (paint gen compat) sys ψ hk unit (physical_Q _ ψ gen)

theorem shifted_scalar (hk : Sector k ψ) (unit : mass ψ = 1)
    {μ : ℝ} (hμ : 0 < μ) (hc : μ < rate Cover.gamma) (hne : k ≠ packing T) :
    0 < weight (torus u v) ψ - μ * ((k : ℝ) - packing T) :=
  field Cover.gamma_ge (physical_estimates ψ gen compat sys hk unit) hμ hc hne

theorem physical_energy (hk : Sector k ψ) (unit : mass ψ = 1) {J : ℝ} (hJ : 0 ≤ J) :
    J * rate Cover.gamma * ((k : ℝ) - packing T) ≤
      (bra ψ (uniformH (torus u v) J ψ - (pol (Face T) J : ℂ) • ψ)).re := by
  rw [torus_shift,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bulk gen compat sys ψ hk unit).2 hJ

theorem extra_energy (hk : Sector (packing T + 1) ψ) (unit : mass ψ = 1)
    {J : ℝ} (hJ : 0 < J) :
    0 < J * rate Cover.gamma ∧ J * rate Cover.gamma ≤
      (bra ψ (uniformH (torus u v) J ψ - (pol (Face T) J : ℂ) • ψ)).re := by
  have h := physical_energy gen compat sys ψ hk unit hJ.le
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,mul_one] at h
  exact ⟨mul_pos hJ (rate_pos Cover.gamma_ge),h⟩

end

/-- The constant precedes even the type of the finite host. No local
estimate or choice of coloring is left to the caller. -/
theorem uniform_bulk :
    ∃ c : ℝ, 0 < c ∧
    ∀ (T : Type) [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T),
      Generated u v → Compatible u v → SystoleAtLeast u v (100*radius) →
      ∀ (ψ : State (Site T)) (k : ℕ), Sector k ψ → mass ψ = 1 →
      ∀ J : ℝ, 0 ≤ J → J * c * ((k : ℝ) - packing T) ≤
        (bra ψ (uniformH (torus u v) J ψ - (pol (Face T) J : ℂ) • ψ)).re := by
  refine ⟨rate Cover.gamma,rate_pos Cover.gamma_ge,?_⟩
  intro A _ _ _ x y g h s φ l hl hu J hJ
  exact physical_energy g h s φ hl hu hJ

open Kagome.Color.Lattice
variable (Λ : AddSubgroup Plane) [Fintype (Plane ⧸ Λ)] [DecidableEq (Plane ⧸ Λ)]
  (ok : preserves Λ) (φ : State (Site (Plane ⧸ Λ)))

theorem lattice_Q : Cover.Qbound (coloring Λ ok) φ :=
  physical_Q _ φ (generated Λ)

include ok in
theorem lattice_energy (short : SystoleAtLeast (east Λ) (north Λ) (100*radius))
    (hk : Sector k φ) (unit : mass φ = 1) {J : ℝ} (hJ : 0 ≤ J) :
    J * rate Cover.gamma * ((k : ℝ) - packing (Plane ⧸ Λ)) ≤
      (bra φ (uniformH (torus (east Λ) (north Λ)) J φ -
        (pol (Face (Plane ⧸ Λ)) J : ℂ) • φ)).re :=
  physical_energy (generated Λ) ((compatible Λ).mpr ok) short φ hk unit hJ

end Kagome.Quantum
