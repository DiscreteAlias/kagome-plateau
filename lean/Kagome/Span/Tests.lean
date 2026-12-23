import Kagome.Span.Basis
import Kagome.Span.Coefficients

/-! Sharp cases in Section 3.3 and two word-level controls on a 1 × 1 cell.
All checks are propositions proved in Lean. -/
set_option autoImplicit false
namespace Kagome.Span.Tests
open Finset Kagome.Disk Grid

def path (x y : Fin 5) := x.val + 1 = y.val ∨ y.val + 1 = x.val
def steps (i : Fin 4) (x : Fin 5) := decide (i.val < x.val)
def ends : Finset (Fin 5) := {0,4}
def three : Finset (Fin 5) := {0,2,4}
def four : Block (Fin 5) := ⟨Fin 4, inferInstance, steps⟩

theorem apart : DisjointCuts path steps := by
  intro x y xy i j hi hj
  unfold path at xy
  simp only [steps, ne_eq, decide_eq_decide] at hi hj
  omega

theorem identical (i : Fin 4) (z : Vec (Fin 5)) (hz : Zone ends z) :
    cutForm (steps i) z = z 4 := by
  unfold cutForm
  rw [sum_eq_single_of_mem 4 (mem_univ _)]
  · simp [mark,steps,i.isLt]
  · intro x _ ne
    by_cases h : x = 0
    · subst x
      simp [mark,steps]
    · rw [hz.2 x (by simp [ends,ne,h]),mul_zero]

theorem fourthPower : Admits (unitNet path) ends four.value ∧
    (∀ z, Zone ends z → four.value z = z 4 ^ 4) ∧ four.value (diff 0 4) = 1 := by
  have fit : Fits (unitNet path) four := fits_iff.mpr apart
  have eq (z : Vec (Fin 5)) (hz : Zone ends z) : four.value z = z 4 ^ 4 := by
    change (∏ i, cutForm (steps i) z) = _
    simp [fun i => identical i z hz]
  refine ⟨blockAdmits fit _,eq,?_⟩
  rw [eq _ (diff_zone (by decide) (by decide))]
  simp [diff,atom]

local instance : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective

theorem threeTooFew : ¬ Cap ends four.value 0 4 3 := by
  intro cap
  obtain ⟨q,hq,eq⟩ := cap 0 (zone0 ends)
  have hd : Zone ends (diff 0 4) := diff_zone (by decide) (by decide)
  have qq : q = Polynomial.X ^ 4 := by
    apply Polynomial.funext
    intro t
    simp only [eq,fourthPower.2.1 _ ((zone0 ends).shift hd t)]
    simp [diff,atom]
  simp [qq] at hq

/-- With the middle mark present both short comparisons cost zero after
peeling. Thus the full residual polynomial must be constant. -/
theorem middleMark {q : Func (Fin 5)} (h : Spends (unitNet path) three q) :
    ∀ z, Zone three z → q z = q 0 := by
  have a : (0 : Fin 5) ∈ three := by decide
  have b : (2 : Fin 5) ∈ three := by decide
  have c : (4 : Fin 5) ∈ three := by decide
  have w : Walk (unitNet path) 0 2 2 :=
    (singleStep (show unitNet path 0 1 1 from ⟨.inl rfl,rfl⟩)).step
      (show unitNet path 1 2 1 from ⟨.inl rfl,rfl⟩)
  have v : Walk (unitNet path) 4 2 2 :=
    (singleStep (show unitNet path 4 3 1 from ⟨.inr rfl,rfl⟩)).step
      (show unitNet path 3 2 1 from ⟨.inr rfl,rfl⟩)
  intro z hz
  let y := z + z 0 • diff 0 2
  have hy : Zone three y := hz.shift (diff_zone a b) _
  have m1 : q z = q y := by simpa [y] using ((h a b (by decide) w).2 z hz).constant 0 (z 0)
  have m2 : q y = q (y + y 4 • diff 4 2) := by
    simpa using ((h c b (by decide) v).2 y hy).constant 0 (y 4)
  have t := eraseZone (u := 0) (hy.shift (diff_zone c b) (y 4)) (by simp [y,diff,atom])
  have u := eraseZone (u := 4) t (by simp [diff,atom])
  rw [m1,m2,oneSiteZero (u := 2) u (by decide)]

def good (i : Bool) : Edge 1 1 := hor 0 (if i then 1 else 0)
def bad (i : Bool) : Edge 1 1 := if i then diag 0 0 else hor 0 0

theorem possible : ∃ a, CoeffEq (I := Bool) (grid 1 1) a ∧ a good ≠ 0 := by
  let A : Assignment (grid 1 1) good := {
    cut := fun i v => decide (v = if i then (1,1) else (0,0))
    selected := by unfold Patch.cross; decide
    apart := by unfold Separated Patch.cross; decide }
  exact (gridWordSupport (by decide) (by decide) good).mpr
    (routeAssignment (gridRegular (by decide) (by decide)) A)

theorem impossible : ¬∃ a, CoeffEq (I := Bool) (grid 1 1) a ∧ a bad ≠ 0 := by
  intro h
  obtain ⟨r,hr⟩ := (gridWordSupport (by decide) (by decide) bad).mp h
  have eq := noPair (i := false) (j := true) (f := ((0,0),false)) hr
    (.inl rfl) (.inr (.inl rfl))
  exact Bool.noConfusion eq

end Kagome.Span.Tests
