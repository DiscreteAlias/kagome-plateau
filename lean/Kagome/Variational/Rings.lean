import Kagome.Variational.Local
import Kagome.Variational.Blocks

/-! The crystal background can have any set of traps removed. All
remaining monochromatic rings together give a single normalized factor. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset
open Plateau (Spins Cells source target first second third Color3 trap signAt productState)

variable {T : Type} [AddCommGroup T] [DecidableEq T] (u v : T) (C : Finset T)

def rings := C.biUnion (ringSites u v)

theorem rings_covers : Covers u v C (rings u v C) := by
  intro i h
  obtain ⟨p,m,hp⟩ := mem_biUnion.mp h
  exact ring_covers u v p m i hp

theorem endpoints (e : Spins T) :
    e ∈ ringSites u v (source u v e) ∧ e ∈ ringSites u v (target u v e) := by
  rcases e with y | y | y <;> simp [ringSites,east,north,diag,source,target]

noncomputable def background : State (Spins T) :=
  productState (trap (· ∈ C) (source u v) (target u v)) C.card (signAt (· ∈ C) (source u v))

theorem background_on : On (rings u v C) (background u v C) := by
  intro w a i m
  by_cases s : source u v i ∈ C
  · exact mem_biUnion.mpr ⟨_,s,(endpoints u v i).1⟩
  by_cases t : target u v i ∈ C
  · exact mem_biUnion.mpr ⟨_,t,(endpoints u v i).2⟩
  exact False.elim (a (Plateau.off_color (trap (· ∈ C) (source u v) (target u v)) C.card
    (signAt (· ∈ C) (source u v)) (by simp [trap,s,t]) m))

theorem background_cancel (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1)
    (mono : ∀ p ∈ C, χ p = 0) (f : Cells T) :
    Plateau.TripleOK (background u v C) (first v f) (second u f) (third f) := by
  have r := Plateau.corner u v χ hu hv 0 f
  obtain ⟨ij,jk,ki⟩ := Plateau.cycle_eq u v f
  by_cases any : source u v (first v f) ∈ C ∨ source u v (second u f) ∈ C ∨
      source u v (third f) ∈ C
  · apply Plateau.triangle_cancels C.card (· ∈ C) (source u v) (target u v) ij jk ki
    unfold Plateau.OneCorner at *
    grind
  · push Not at any
    let L := trap (· ∈ C) (source u v) (target u v)
    let σ := signAt (· ∈ C) (source u v)
    have i : L (first v f) = none := by simp [L,trap,ij,any.1,any.2.1]
    have j : L (second u f) = none := by simp [L,trap,jk,any.2.1,any.2.2]
    have k : L (third f) = none := by simp [L,trap,ki,any.2.2,any.1]
    refine ⟨fun w => ?_,fun _ m _ => Plateau.off_color L C.card σ i m,
      fun _ m _ => Plateau.off_color L C.card σ j m,
      fun _ m _ => Plateau.off_color L C.card σ k m⟩
    change Plateau.eraseRow _ (productState L C.card σ) w +
      Plateau.eraseRow _ (productState L C.card σ) w +
      Plateau.eraseRow _ (productState L C.card σ) w = 0
    rw [Plateau.off_row L _ _ i,Plateau.off_row L _ _ j,Plateau.off_row L _ _ k,add_zero,add_zero]

variable [Fintype T] (Δ : ℝ)

/-- A concrete state in the *full* physical spin space at saturation. -/
def Attains (X : Finset (Spins T)) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ p : State (Spins T), On X p ∧ mass p = 1 ∧ Sector k p ∧ cost u v Δ (1+2*Δ) p = ε

theorem normalize {X : Finset (Spins T)} {p : State (Spins T)} {k : ℕ}
    (onS : On X p) (s : Sector k p) (nz : p ≠ 0) :
    Attains u v Δ X k (cost u v Δ (1+2*Δ) p / mass p) := by
  refine ⟨Plateau.unitFactor p • p,?_,Plateau.normalized nz,Plateau.pure_scale s _,?_⟩
  · intro w a
    exact onS w (fun e => a (by simp [e]))
  · rw [cost,Plateau.form_scale,Plateau.factor_size nz,inv_mul_eq_div]
    rfl

theorem remaining_rings (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1)
    (mono : ∀ p ∈ C, χ p = 0) :
    Attains u v Δ (rings u v C) C.card 0 := by
  have nz : background u v C ≠ 0 :=
    Plateau.witness (· ∈ C) (source u v) (target u v) C (fun _ h => h) Sum.inl (fun _ => rfl)
  have a := normalize u v Δ (background_on u v C) (Plateau.product_pure _ _ _) nz
  rw [cost_zero Δ u v (background_cancel u v C χ hu hv mono),zero_div] at a
  exact a

end Kagome.Variational
