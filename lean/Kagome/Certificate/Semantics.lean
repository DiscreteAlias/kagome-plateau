import Kagome.Certificate.Compute
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! Interpret the finite table on actual site subsets. This development
is independent of both the coordinates and the numerical data. -/
set_option autoImplicit false
namespace Kagome.Local29
open Finset

def child (occupied : Bool) : Tree → Tree
  | .fork l r => if occupied then r else l
  | _ => .absent

def terminal : Tree → ℤ
  | .value a => a
  | _ => 0

variable {α : Type} [DecidableEq α]

noncomputable def read : List α → Tree → Finset α → ℤ
  | [], t, _ => terminal t
  | x :: xs, t, w => read xs (child (decide (x ∈ w)) t) w

def mode (L R : Finset α) (x : α) : Gate :=
  if x ∈ L then (if x ∈ R then .both else .left) else
    (if x ∈ R then .right else .free)

theorem read_blank (xs : List α) (w : Finset α) : read xs .absent w = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

theorem read_irrelevant {x : α} {xs : List α} (h : x ∉ xs) (t : Tree) (w : Finset α) :
    read xs t (insert x w) = read xs t w := by
  induction xs generalizing t with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [read,mem_insert,Ne.symm h.1,false_or,ih h.2]

theorem read_weight {xs : List α} (nd : xs.Nodup) {t : Tree} {n : ℕ}
    (ok : five t n = true) {w : Finset α} (sub : w ⊆ xs.toFinset)
    (nz : read xs t w ≠ 0) : n + w.card = 5 := by
  induction xs generalizing t n w with
  | nil =>
    have e : w = ∅ := by simpa using sub
    cases t with
    | value a => simpa [e,five] using ok
    | absent | fork => exact False.elim (nz rfl)
  | cons x xs ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at sub
    cases t with
    | absent => exact False.elim (nz (read_blank _ _))
    | value => exact False.elim (nz (read_blank xs _))
    | fork a b =>
      rw [five,Bool.and_eq_true] at ok
      by_cases hx : x ∈ w
      · have f : w.erase x ⊆ xs.toFinset := by
          intro j m
          obtain ⟨ne,mem⟩ := mem_erase.mp m
          exact (mem_insert.mp (sub mem)).resolve_left ne
        have p : read xs b (w.erase x) ≠ 0 := by
          rw [← read_irrelevant out b (w.erase x),insert_erase hx]
          simpa [read,hx,child] using nz
        have z := ih nd' ok.2 f p
        have := card_erase_add_one hx
        omega
      · have f : w ⊆ xs.toFinset := by
          intro j m
          exact (mem_insert.mp (sub m)).resolve_left (fun e => hx (e ▸ m))
        exact ih nd' ok.1 f (by simpa [read,hx,child] using nz)

theorem contract_nil (t u : Tree) :
    contract [] t u = terminal t * terminal u := by
  cases t <;> cases u <;> first | rfl | simp only [terminal,mul_zero,zero_mul]; rfl

theorem contract_left (ops : List Gate) (t : Tree) : contract ops .absent t = 0 := by
  cases ops <;> rfl

theorem contract_right (ops : List Gate) (t : Tree) : contract ops t .absent = 0 := by
  cases ops <;> cases t <;> rfl

theorem contract_free (ops : List Gate) (t u : Tree) :
    contract (.free :: ops) t u =
      contract ops (child false t) (child false u) + contract ops (child true t) (child true u) := by
  cases t <;> cases u <;>
    first | rfl | simp only [child,contract_right,contract_left,add_zero] <;> rfl

theorem contract_forced (L R : Finset α) {x : α} (h : x ∈ L ∪ R)
    (ops : List Gate) (t u : Tree) :
    contract (mode L R x :: ops) t u =
      contract ops (child (decide (x ∈ L)) t) (child (decide (x ∈ R)) u) := by
  by_cases a : x ∈ L <;> by_cases b : x ∈ R
  all_goals simp [a,b,mode] at h ⊢
  all_goals cases t <;> cases u <;> first | rfl | simp only [child,contract_right,contract_left] <;> rfl


/-- At each unforced site the spectator subset makes the same decision
on the two sides. Left and right marks are inserted after that choice. -/
theorem contraction (xs : List α) (nd : xs.Nodup) (L R : Finset α) (t u : Tree) :
    contract (xs.map (mode L R)) t u =
      ∑ w ∈ (xs.toFinset \ (L ∪ R)).powerset, read xs t (w ∪ L) * read xs u (w ∪ R) := by
  induction xs generalizing t u with
  | nil => simp [contract_nil,read]
  | cons x xs ih =>
    obtain ⟨out,d⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,List.map_cons]
    have fresh (w : Finset α) (m : w ∈ (xs.toFinset \ (L ∪ R)).powerset) : x ∉ w := by
      intro h
      exact out (List.mem_toFinset.mp (mem_sdiff.mp (mem_powerset.mp m h)).1)
    by_cases g : x ∈ L ∪ R
    · have eq : insert x xs.toFinset \ (L ∪ R) = xs.toFinset \ (L ∪ R) := by
        ext y
        by_cases e : y = x
        · subst y; simp [g]
        · simp [e]
      rw [contract_forced L R g,eq,ih d]
      apply sum_congr rfl
      intro w m
      simp only [read,mem_union,fresh w m,false_or]
    · have eq : insert x xs.toFinset \ (L ∪ R) = insert x (xs.toFinset \ (L ∪ R)) := by
        ext y
        by_cases e : y = x
        · subst y; simp [g]
        · simp [e]
      have gx : x ∉ xs.toFinset \ (L ∪ R) := by simp [out]
      obtain ⟨a,b⟩ := notMem_union.mp g
      have free : mode L R x = .free := by simp [mode,a,b]
      rw [eq,sum_powerset_insert gx,free,contract_free,ih d,ih d]
      apply congrArg₂ (· + ·)
      · apply sum_congr rfl
        intro w m
        simp [read,fresh w m,a,b]
      · apply sum_congr rfl
        intro w _
        simp [read,insert_union,read_irrelevant out]

end Kagome.Local29
