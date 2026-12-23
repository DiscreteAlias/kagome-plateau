import Kagome.Plateau.Crystal

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! The only input from the high-field energy proof is Floor. All competing
sectors and arbitrary mixtures of them are treated here. -/
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T)

def Floor (c : ℝ) : Prop :=
  ∀ k : ℕ, ∀ ψ : Vec (Spins T), Pure k ψ → size ψ = 1 →
    c * ((k : ℝ) - filling T) ≤ form (K u v) ψ

theorem cost {k : ℕ} {ψ : Vec (Spins T)} (p : Pure k ψ) (n : size ψ = 1) (J h : ℝ) :
    form (H u v J h) ψ - reference T J h =
      J * form (K u v) ψ - (3*J-h) * ((k : ℝ) - filling T) := by
  rw [shift_form,moment_form p n,n,reference,spinValue,spinValue]
  ring

variable {c J h : ℝ} (floor : Floor u v c) (pos : 0 < J)
  (lo : (3-c)*J < h) (hi : h < 3*J)

include floor pos lo hi in
theorem pin : SectorBounds (H u v J h) (filling T) (reference T J h) := by
  intro k ψ p n
  have zero := mul_nonneg pos.le (K_nonneg u v ψ)
  have book := cost u v p n J h
  rcases lt_trichotomy k (filling T) with lt|eq|gt
  · have step := mul_neg_of_pos_of_neg (sub_pos.mpr hi)
      (sub_neg.mpr (Nat.cast_lt.mpr lt) : (k : ℝ) - filling T < 0)
    have s : reference T J h < form (H u v J h) ψ := by linarith only [zero,step,book]
    exact ⟨s.le,fun bad => (s.ne' bad).elim⟩
  · rw [eq,sub_self,mul_zero,sub_zero] at book
    exact ⟨sub_nonneg.mp (zero.trans book.ge),fun _ => eq⟩
  · have step := mul_lt_mul_of_pos_right (show 3*J-h < J*c by linarith only [lo])
      (sub_pos.mpr (Nat.cast_lt.mpr gt) : 0 < (k : ℝ) - filling T)
    have paid := mul_le_mul_of_nonneg_left (floor k ψ p n) pos.le
    have s : reference T J h < form (H u v J h) ψ := by linarith only [paid,step,book]
    exact ⟨s.le,fun bad => (s.ne' bad).elim⟩

include floor pos lo hi in
theorem lower_all (ψ : Vec (Spins T)) :
    reference T J h * size ψ ≤ form (H u v J h) ψ :=
  (full_space (H_preserves u v J h) (pin u v floor pos lo hi) ψ).1

variable (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1)

include floor pos lo hi hu hv

theorem exact_minimum (ψ : Vec (Spins T)) :
    Ground (H u v J h) ψ ↔
      size ψ = 1 ∧ form (H u v J h) ψ = reference T J h ∧ Pure (filling T) ψ :=
  ground_iff (H_preserves u v J h) (pin u v floor pos lo hi)
    (crystal_unit u v χ 0) (crystal_value u v χ hu hv 0 J h) ψ

theorem crystal_ground (a : Color3) :
    Ground (H u v J h) (periodicState u v χ a) :=
  (exact_minimum u v floor pos lo hi χ hu hv _).mpr
    ⟨crystal_unit _ _ _ _,crystal_value u v χ hu hv a J h,crystal_pure u v χ hu a⟩

theorem plateau {ψ : Vec (Spins T)} (g : Ground (H u v J h) ψ) :
    Pure (filling T) ψ ∧
    moment (Spins T) ψ = (((7/18 : ℝ) * Fintype.card (Spins T) : ℝ) : ℂ) • ψ ∧
    fraction ψ = 7/9 ∧
    form (H u v J h) ψ = (Fintype.card (Spins T) : ℝ) * density J h := by
  obtain ⟨n,eq,fixed⟩ := (exact_minimum u v floor pos lo hi χ hu hv ψ).mp g
  have card := spins_eq u χ hu
  have mz : spinValue (Spins T) (filling T) = (7/18:ℝ) * Fintype.card (Spins T) := by
    rw [spinValue,card]
    push_cast
    ring
  exact ⟨fixed,by rw [moment_eigen fixed,mz],ratio fixed n card Fintype.card_pos,
    eq.trans (density_formula u χ hu J h)⟩

end Kagome.Plateau
