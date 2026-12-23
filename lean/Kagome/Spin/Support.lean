import Kagome.Spin.States

/-! End-to-end statements. Each conclusion uses one simultaneous family
of disjoint routes through precisely the measured spins. The reverse
direction constructs some state containing that measured configuration. -/
set_option autoImplicit false
namespace Kagome.Spin
open Kagome.Disk Kagome.Span Kagome.Span.Grid

variable {m n : ℕ} {J : ℝ}

theorem wordKernel {I : Type} [Fintype I] [DecidableEq I]
    (hm : 0 < m) (hn : 0 < n) (w : I → Edge m n) :
    (∃ ψ : State (Edge m n), K (grid m n) ψ = 0 ∧ words ψ w ≠ 0) ↔
      ∃ r, Routing (grid m n) w r := by
  rw [← gridWordSupport hm hn w]
  constructor
  · rintro ⟨ψ,h,nz⟩
    exact ⟨words ψ,to_coeff ((kernel_iff _ _).mp h),nz⟩
  · rintro ⟨a,eqs,nz⟩
    exact ⟨restore a,cancels_kernel (restore_cancels eqs),
      by rwa [words_restore eqs.symmetric eqs.repeated]⟩

/-- No fixed-sector assumption in the forward implication. -/
theorem gridKernel (hm : 0 < m) (hn : 0 < n) (s : Finset (Edge m n)) :
    (∃ ψ : State (Edge m n), K (grid m n) ψ = 0 ∧ ψ s ≠ 0) ↔
      ∃ r, Routing (grid m n) (listed s) r := by
  simpa only [listed_value] using wordKernel hm hn (listed s)

/-- The event s has positive probability in some normalized zero-energy
state exactly when all its edges can be routed simultaneously. -/
theorem gridEnergy (hm : 0 < m) (hn : 0 < n) (hJ : 0 < J) (s : Finset (Edge m n)) :
    (∃ ψ : State (Edge m n), mass ψ = 1 ∧ energy (grid m n) J ψ = 0 ∧
      0 < Complex.normSq (ψ s)) ↔ ∃ r, Routing (grid m n) (listed s) r := by
  rw [← gridKernel hm hn s]
  constructor
  · rintro ⟨ψ,_,h,p⟩
    exact ⟨ψ,(energy_zero_iff _ hJ _).mp h,(prob_iff _).mp p⟩
  · rintro ⟨ψ,h,nz⟩
    obtain ⟨φ,u,_,z,p⟩ := normalize_kernel _ h nz
    exact ⟨φ,u,(energy_zero_iff _ hJ _).mpr z,p⟩

/-- Physical spin operators and a measured subset only. The witnessing
vector can always be chosen in the correct number eigenspace. -/
theorem gridPhysical (hm : 0 < m) (hn : 0 < n) (hJ : 0 < J) (s : Finset (Edge m n)) :
    (∃ ψ : State (Edge m n), mass ψ = 1 ∧
      flips ψ = (s.card : ℂ) • ψ ∧
      H (grid m n) J ψ = (pol (Triangle m n) J : ℂ) • ψ ∧
      0 < Complex.normSq (ψ s)) ↔ ∃ r, Routing (grid m n) (listed s) r := by
  rw [← gridKernel hm hn s]
  constructor
  · rintro ⟨ψ,_,_,h,p⟩
    exact ⟨ψ,(relative_zero_iff _ hJ _).mp ((atPol_iff _ _ _).mp h),(prob_iff _).mp p⟩
  · rintro ⟨ψ,h,nz⟩
    obtain ⟨φ,u,k,z,p⟩ := normalize_kernel _ h nz
    exact ⟨φ,u,(sector_number _ _).mp k,
      (atPol_iff _ _ _).mpr ((relative_zero_iff _ hJ _).mpr z),p⟩

theorem grid_pol (m n : ℕ) (J : ℝ) : pol (Triangle m n) J = -3 * J * m * n := by
  simp only [pol,Triangle,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  push_cast
  ring

end Kagome.Spin
