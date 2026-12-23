import Kagome.Plateau.Cycle
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! The three spin labels at x are the directed edges x → x+u,
x+v → x and x+u → x+v. On a down triangle the same edges occur
in the opposite geometric sense but still form a directed cycle. -/
abbrev Spins (T : Type) := T ⊕ T ⊕ T
abbrev Cells (T : Type) := T × Bool
abbrev Color3 := ZMod 3

variable {T : Type} [AddCommGroup T] (u v : T)

def source : Spins T → T
  | .inl x => x
  | .inr (.inl x) => x+v
  | .inr (.inr x) => x+u

def target : Spins T → T
  | .inl x => x+u
  | .inr (.inl x) => x
  | .inr (.inr x) => x+v

def first : Cells T → Spins T
  | (x,b) => .inl (if b then x+v else x)
def second : Cells T → Spins T
  | (x,b) => if b then .inr (.inl (x+u)) else .inr (.inr x)
def third : Cells T → Spins T
  | (x,b) => if b then .inr (.inr x) else .inr (.inl x)

theorem cycle_eq (f : Cells T) :
    target u v (first v f) = source u v (second u f) ∧
    target u v (second u f) = source u v (third f) ∧
    target u v (third f) = source u v (first v f) := by
  rcases f with ⟨x,b⟩
  cases b <;> simp [source,target,first,second,third,add_right_comm]

theorem all_different (f : Cells T) :
    first v f ≠ second u f ∧ second u f ≠ third f ∧ third f ≠ first v f := by
  rcases f with ⟨x,b⟩
  cases b <;> simp [first,second,third]

variable (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1) (a : Color3)

include hu hv in
theorem increment (e : Spins T) : χ (target u v e) = χ (source u v e) + 1 := by
  have h : (-1:Color3) = 1+1 := by decide
  rcases e with x|x|x
  · simp [source,target,hu]
  · simp [source,target,hv]
  · simp only [target,source,map_add,hu,hv,h,add_assoc]

theorem rainbow : ∀ x a : Color3, OneCorner (· = a) x (x+1) (x+1+1) := by
  unfold OneCorner
  decide

include hu hv in
theorem corner (f : Cells T) :
    OneCorner (fun x => χ x = a) (source u v (first v f))
      (source u v (second u f)) (source u v (third f)) := by
  have h := cycle_eq u v f
  have j := increment u v χ hu hv (first v f)
  have k := increment u v χ hu hv (second u f)
  rw [h.1] at j
  rw [h.2.1,j] at k
  simp only [OneCorner,j,k]
  exact rainbow (χ (source u v (first v f))) a

variable [Fintype T] [DecidableEq T]

def cellsOf := univ.filter (fun x => χ x = a)

noncomputable def crystal : Vec (Spins T) :=
  productState (trap (fun x => χ x = a) (source u v) (target u v)) (cellsOf χ a).card
    (signAt (fun x => χ x = a) (source u v))

theorem crystal_ne : crystal u v χ a ≠ 0 :=
  witness (fun x => χ x = a) (source u v) (target u v)
    (cellsOf χ a) (fun _ h => (mem_filter.mp h).2) Sum.inl (fun _ => rfl)

include hu hv in
theorem crystal_cancel (f : Cells T) :
    TripleOK (crystal u v χ a) (first v f) (second u f) (third f) :=
  triangle_cancels _ _ _ _ (cycle_eq u v f).1 (cycle_eq u v f).2.1
    (cycle_eq u v f).2.2 (corner u v χ hu hv a f)

omit [DecidableEq T] in
include hu in
theorem equal_cells (b : Color3) : (cellsOf χ a).card = (cellsOf χ b).card := by
  let d := (b-a).val • u
  have hd : χ d = b-a := by
    simp [d,map_nsmul,hu,nsmul_eq_mul,Color3]
  apply card_bij (fun x _ => x + d)
  · intro x hx
    have h : χ x = a := (mem_filter.mp hx).2
    simp [cellsOf,h,hd]
  · intro _ _ _ _ e
    exact add_right_cancel e
  intro y hy
  have h : χ y = b := (mem_filter.mp hy).2
  refine ⟨y-d,?_,sub_add_cancel _ _⟩
  simp [cellsOf,h,hd]

omit [DecidableEq T] in
include hu in
theorem cell_count : Fintype.card T = 3 * (cellsOf χ a).card := by
  have h : ∑ b : Color3, (cellsOf χ b).card = Fintype.card T := by
    simp only [cellsOf,card_filter]
    rw [sum_comm]
    simp
  have h' : ∀ b, (cellsOf χ b).card = (cellsOf χ a).card :=
    fun b => equal_cells u χ hu b a
  simpa only [h',sum_const,card_univ,smul_eq_mul,show Fintype.card Color3 = 3 from ZMod.card 3]
    using h.symm

omit [DecidableEq T] in
include hu in
theorem spin_count : Fintype.card (Spins T) = 9 * (cellsOf χ a).card := by
  simp only [Spins,Fintype.card_sum,cell_count u χ hu a]
  omega

include hu in
theorem crystal_sector : Pure (Fintype.card T / 3) (crystal u v χ a) := by
  rw [show Fintype.card T / 3 = (cellsOf χ a).card from by
    have := cell_count u χ hu a; omega]
  exact product_pure _ _ _

end Kagome.Plateau
