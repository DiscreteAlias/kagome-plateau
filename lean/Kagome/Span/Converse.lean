import Kagome.Span.Grid
import Mathlib.Data.ZMod.Defs

/-! Each paired dual route on a grid is itself a cut. Integrate its edge
indicator modulo two, using the same lemma as for complex exactness. -/
set_option autoImplicit false
namespace Kagome.Span.Grid
open Kagome.Disk

theorem routeParity {V E F : Type} {P : Patch V E F} {e : E} {p : Chain E}
    (r : Route P e p) (x : E → ZMod 2) (hx : ∀ d, x d = 1 ↔ p.has d) (f : F) :
    x (P.a f) + x (P.b f) + x (P.c f) = 0 := by
  have h : x (P.a f) + x (P.b f) + x (P.c f) ≠ 0 →
      (p.has (P.a f) ∧ ¬p.has (P.b f) ∧ ¬p.has (P.c f)) ∨
      (¬p.has (P.a f) ∧ p.has (P.b f) ∧ ¬p.has (P.c f)) ∨
      (¬p.has (P.a f) ∧ ¬p.has (P.b f) ∧ p.has (P.c f)) ∨
      (p.has (P.a f) ∧ p.has (P.b f) ∧ p.has (P.c f)) := by
    simp only [← hx]
    generalize x (P.a f) = a
    generalize x (P.b f) = b
    generalize x (P.c f) = c
    revert a b c
    decide
  by_contra bad
  have odd := h bad
  have visit : P.visits p.has f := by
    rcases odd with a | b | c | d
    · exact ⟨_,.inl rfl,a.1⟩
    · exact ⟨_,.inr (.inl rfl),b.2.1⟩
    · exact ⟨_,.inr (.inr rfl),c.2.2⟩
    · exact ⟨_,.inl rfl,d.1⟩
  obtain ⟨a,b,ne,pair⟩ := r.paired f visit
  have pa := (pair a).mpr (.inl rfl)
  have pb := (pair b).mpr (.inr rfl)
  have ca := (pair (P.a f)).mp
  have cb := (pair (P.b f)).mp
  have cc := (pair (P.c f)).mp
  have ab := P.dab f
  have bc := P.dbc f
  have ac := P.dca f
  unfold Patch.onFace at pa pb ca cb cc
  clear h pair visit bad
  grind

variable {m n : ℕ}

theorem gridCut {e : Edge m n} {p : Chain (Edge m n)} (r : Route (grid m n) e p) :
    ∃ A, ∀ d, (grid m n).cross A d ↔ p.has d := by
  classical
  let x (d : Edge m n) : ZMod 2 := if p.has d then 1 else 0
  have hx : ∀ d, x d = 1 ↔ p.has d := by
    intro d
    by_cases h : p.has d
    · simp [x,h]
    · simp only [x, if_neg h, h, iff_false]; decide
  obtain ⟨g,hg⟩ := gridPotential x (routeParity r x hx)
  refine ⟨fun v => decide (g v = 1), ?_⟩
  intro d
  unfold Patch.cross
  rw [← hx,hg]
  exact (by decide : ∀ a b : ZMod 2, decide (a = 1) ≠ decide (b = 1) ↔ b - a = 1) _ _

variable {I : Type} {w : I → Edge m n} {routes : I → Chain (Edge m n)}

theorem gridAssignment (hm : 0 < m) (hn : 0 < n) (r : Routing (grid m n) w routes) :
    Nonempty (Assignment (grid m n) w) := by
  choose A hA using fun i => gridCut (r.route i)
  refine ⟨⟨A, fun i => (hA i _).mpr (r.route i).contains, ?_⟩⟩
  intro i j e hi hj
  obtain ⟨f,hf⟩ := gridCovered hm hn e
  exact r.disjoint i j f ⟨e,hf,(hA i e).mp hi⟩ ⟨e,hf,(hA j e).mp hj⟩

theorem gridSupport [Fintype I] [DecidableEq I] (hm : 0 < m) (hn : 0 < n)
    (w : I → Edge m n) :
    (∃ B : MultilinearMap ℂ (fun _ : I => Edge m n → ℂ) ℂ,
      FaceEquations (grid m n) B ∧ B (fun i => atom (w i)) ≠ 0) ↔
      ∃ routes, Routing (grid m n) w routes := by
  constructor
  · rintro ⟨B,eqs,nz⟩
    exact gridRouting hm hn w eqs nz
  · rintro ⟨r,hr⟩
    obtain ⟨a⟩ := gridAssignment hm hn hr
    exact ⟨witness a, ⟨witnessSymmetric a,witnessSquareFree (gridRegular hm hn) a,
      witnessCancels a⟩,witnessNonzero a⟩

end Kagome.Span.Grid
