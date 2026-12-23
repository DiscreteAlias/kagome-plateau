import Kagome.Plateau.Minimum

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! A product of one-flip states on disjoint traps. The optional label
selects the trap to which a site belongs. No ordering of the traps is used. -/
variable {E T : Type} [DecidableEq T] (label : E → Option T) (q : ℕ) (sgn : E → ℂ)

def Admissible (w : Finset E) : Prop :=
  w.card = q ∧ none ∉ w.image label ∧ (w.image label).card = w.card

noncomputable def productState : Vec E := by
  classical
  exact fun w => if Admissible label q w then ∏ e ∈ w, sgn e else 0

theorem product_pure : Pure q (productState label q sgn) := by
  classical
  intro w h
  exact if_neg fun v : Admissible label q w => h v.1

theorem product_ne {w : Finset E} (ok : Admissible label q w)
    (nz : ∀ e ∈ w, sgn e ≠ 0) : productState label q sgn ≠ 0 := by
  classical
  intro hz
  have h := congrFun hz w
  simp only [productState,if_pos ok,Pi.zero_apply] at h
  exact (prod_ne_zero_iff.mpr nz) h

theorem off_color {e : E} (out : label e = none) {w : Finset E} (m : e ∈ w) :
    productState label q sgn w = 0 := by
  classical
  exact if_neg fun h : Admissible label q w => h.2.1 (mem_image.mpr ⟨e,m,out⟩)

theorem collision {e f : E} (ne : e ≠ f) (same : label e = label f)
    {w : Finset E} (he : e ∈ w) (hf : f ∈ w) : productState label q sgn w = 0 := by
  classical
  exact if_neg fun h : Admissible label q w => ne ((card_image_iff.mp h.2.2) he hf same)

variable [DecidableEq E]

noncomputable def eraseRow (e : E) (ψ : Vec E) (w : Finset E) :=
  if e ∈ w then (0:ℂ) else ψ (insert e w)

theorem off_row {e : E} (out : label e = none) (w : Finset E) :
    eraseRow e (productState label q sgn) w = 0 := by
  unfold eraseRow
  split
  · rfl
  · exact off_color label q sgn out (mem_insert_self _ _)

/-- Destructive interference with no assumption on the exterior.
If one of the two sites is already occupied, the opposite insertion collides. -/
theorem opposite_rows {e f : E} (ne : e ≠ f) (same : label e = label f)
    (opp : sgn e = -sgn f) (w : Finset E) :
    eraseRow e (productState label q sgn) w + eraseRow f (productState label q sgn) w = 0 := by
  classical
  unfold eraseRow
  by_cases he : e ∈ w
  · rw [if_pos he,zero_add]
    split
    · rfl
    · exact collision label q sgn ne same (mem_insert_of_mem he) (mem_insert_self _ _)
  by_cases hf : f ∈ w
  · rw [if_pos hf,add_zero,if_neg he]
    exact collision label q sgn ne same (mem_insert_self _ _) (mem_insert_of_mem hf)
  have equiv : Admissible label q (insert e w) ↔ Admissible label q (insert f w) := by
    simp only [Admissible,card_insert_of_notMem he,card_insert_of_notMem hf,image_insert,same]
  simp only [if_neg he,if_neg hf,productState,equiv,prod_insert he,prod_insert hf,opp]
  split <;> simp

end Kagome.Plateau
