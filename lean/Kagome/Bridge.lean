import Kagome.Patch
import Kagome.Groups

/-!
Connected conditional bulk result. The parameters represent a finite word
basis W, a finite additive group of centers T, a face set A and a set G of
exterior groups. This does not construct such data for a kagome state.
-/

set_option autoImplicit false

namespace Kagome.Guide

open Complex

variable {W T A G : Type*} [Fintype W] [DecidableEq W] [Fintype T] [AddCommGroup T]
  [Fintype A] [Fintype G] {q k : ℕ} {Γ E : ℝ}

/-- Obligations to discharge from the lattice and quantum state.
No final estimate (P), (Q) or (D) is a field of this structure. -/
structure Model (W T A G : Type*) [Fintype W] [DecidableEq W] [Fintype T] [AddCommGroup T]
    [Fintype A] [Fintype G] (Γ : ℝ) (q k : ℕ) (E : ℝ) where
  ψ : W → ℂ
  normalized : ∑ w, normSq (ψ w) = 1
  data : W → PatchData T q k
  spectral : SpectralData W T A ψ (fun w => (data w).I) Γ E
  groups : Triangle.Groups W G
  cover : ∀ w, (∑ x, (data w).Z x) ≤ groups.hits w
  leakage : ∀ w, groups.leak w ≤
    ((∑ x, (data w).F x) + (∑ x, (data w).Z x)) / 2^100
  budget : groups.spent ψ ≤ 2^18 * E

/-- The three inputs of guide p. 9 follow from this abstract model. -/
noncomputable def Model.estimates (m : Model W T A G Γ q k E) : Estimates Γ q k E :=
  fromWords m.data (fun w => normSq (m.ψ w)) (fun _ => normSq_nonneg _)
    m.normalized (energy_nonneg m.spectral) (patch m.spectral)
    (Triangle.ambiguity m.groups m.ψ (fun w => ∑ x, (m.data w).F x)
      (fun w => ∑ x, (m.data w).Z x) E m.cover m.leakage m.budget)

/-- The same constant is chosen before all the spaces, counts and energies.
The finite-dimensional types here live in Type 0. -/
theorem uniformFromModel (hΓ : 1 ≤ Γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W T A G : Type) [Fintype W] [DecidableEq W] [Fintype T]
      [AddCommGroup T] [Fintype A] [Fintype G] (q k : ℕ) (E : ℝ),
      Model W T A G Γ q k E → c * ((k : ℝ) - q) ≤ E :=
  ⟨rate Γ, rate_pos hΓ, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m => sector hΓ m.estimates⟩

/-- The one-extra-flip stress test with the positive failure term retained. -/
theorem oneExtraFromModel (hΓ : 1 ≤ Γ) (m : Model W T A G Γ q (q+1) E) :
    6 + (∑ w, normSq (m.ψ w) * ∑ x, (m.data w).F x) / 2^53 ≤ 2^41 * Γ * E ∧
      rate Γ ≤ E :=
  ⟨oneExtra hΓ m.estimates, oneExtra_floor hΓ m.estimates⟩

theorem fieldFromModel (hΓ : 1 ≤ Γ) (m : Model W T A G Γ q k E)
    {μ : ℝ} (hμ : 0 < μ) (hc : μ < rate Γ) (hne : k ≠ q) :
    0 < E - μ * ((k : ℝ) - q) :=
  field hΓ m.estimates hμ hc hne

end Kagome.Guide
