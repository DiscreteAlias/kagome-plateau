import Kagome.Plateau.Limit
import Kagome.Plateau.Operators
import Kagome.Quantum.Bulk

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! The field interval and its physical conclusions. No sector estimate,
local gap hypothesis or unproved crystal assumption remains. -/
open Kagome.Projection.Periodic Kagome.Color

noncomputable def width := Guide.rate Cover.gamma

theorem width_pos : 0 < width := Guide.rate_pos Cover.gamma_ge

theorem from_guide : Uniform (100*2^100) width := by
  intro T _ _ _ u v gen sys χ hu hv k ψ hk n
  let p : Paint u v := ⟨χ,hu,hv⟩
  rw [same_weight]
  exact (Quantum.bulk gen (paint_compatible p) sys ψ hk n).2

def Periodic (J h : ℝ) : Prop :=
  ∀ (T : Type) [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T),
    Generated u v → Compatible u v → SystoleAtLeast u v (100*2^100) →
    (∃ ψ, Ground (H u v J h) ψ) ∧
    ∀ ψ, Ground (H u v J h) ψ →
      Spin.Sector (packing T) ψ ∧
      H u v J h ψ = (reference T J h : ℂ) • ψ ∧
      moment (Spins T) ψ = (((7/18:ℝ) * Fintype.card (Site T) : ℝ) : ℂ) • ψ ∧
      fraction ψ = 7/9 ∧
      form (H u v J h) ψ = Fintype.card (Site T) * density J h

theorem periodic_plateau {J h : ℝ} (pos : 0 < J) (lo : (3-width)*J < h) (hi : h < 3*J) :
    Periodic J h := by
  intro T _ _ _ u v gen compat sys
  let p := paint gen compat
  have f := from_guide T u v gen sys p.hue p.east p.north
  refine ⟨⟨_,crystal_ground u v f pos lo hi p.hue p.east p.north 0⟩,?_⟩
  intro ψ g
  obtain ⟨s,m,r,e⟩ := plateau u v f pos lo hi p.hue p.east p.north g
  exact ⟨s,ground_eigen u v p.hue p.east p.north f pos lo hi g,m,r,e⟩

theorem open_plateau {J h : ℝ} (pos : 0 < J) (lo : (3-width)*J < h) (hi : h < 3*J) :
    Thermodynamic J h := open_limit from_guide pos lo hi

/-- One positive field width for all coupling constants and all shapes.
The open boxes need no period or coloring assumption on their side lengths. -/
theorem seven_ninths :
    ∃ c : ℝ, 0 < c ∧ ∀ J : ℝ, 0 < J →
      (3-c)*J < 3*J ∧ ∀ h : ℝ, (3-c)*J < h → h < 3*J →
        Periodic J h ∧ Thermodynamic J h := by
  refine ⟨width,width_pos,fun J p => ⟨?_,fun h l r =>
    ⟨periodic_plateau p l r,open_plateau p l r⟩⟩⟩
  exact mul_lt_mul_of_pos_right (sub_lt_self _ width_pos) p

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T) (gen : Generated u v)
  (compat : Compatible u v) (sys : SystoleAtLeast u v (100*2^100))
  {J h : ℝ} (pos : 0 < J) (lo : (3-width)*J < h) (hi : h < 3*J)

include gen compat sys pos lo hi

theorem three_states (a : Color3) :
    Ground (H u v J h) (periodicState u v (paint gen compat).hue a) :=
  let p := paint gen compat
  crystal_ground u v (from_guide T u v gen sys p.hue p.east p.north)
    pos lo hi p.hue p.east p.north a

theorem all_minimizers (ψ : Spin.State (Site T)) :
    Ground (H u v J h) ψ ↔ Spin.mass ψ = 1 ∧ Spin.Sector (packing T) ψ ∧
      Spin.K (torus u v) ψ = 0 := by
  let p := paint gen compat
  rw [← same_K]
  exact ground_kernel u v p.hue p.east p.north (from_guide T u v gen sys p.hue p.east p.north)
    pos lo hi ψ

end Kagome.Plateau
