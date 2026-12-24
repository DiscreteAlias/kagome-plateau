import Kagome.Certificate.Semantics

/-! Ordinals in the signed coefficient stream, counting even zero-valued
leaves. High branches precede low branches, as in lexicographic order on
the increasing lists of occupied positions in a fixed sector. -/
set_option autoImplicit false
namespace Kagome.Local29

noncomputable def entries : Tree → List ℤ
  | .absent => []
  | .value a => [a]
  | .fork l r => entries r ++ entries l

theorem length_entries (t : Tree) : (entries t).length = leafCount t := by
  induction t with
  | absent => rfl
  | value => rfl
  | fork _ _ ih jh => simp [entries,leafCount,ih,jh,Nat.add_comm]

variable {α : Type} [DecidableEq α]

/-- A zero coefficient can have an index. An absent word never has one. -/
noncomputable def present : List α → Tree → Finset α → Bool
  | [], .value _, _ => true
  | [], _, _ => false
  | x :: xs, t, w => present xs (child (decide (x ∈ w)) t) w

noncomputable def indexOfWord : List α → Tree → Finset α → ℕ
  | x :: xs, .fork l r, w =>
      if x ∈ w then indexOfWord xs r w else leafCount r + indexOfWord xs l w
  | _, _, _ => 0

theorem no_entry (xs : List α) (w : Finset α) : present xs .absent w = false := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem omitted {xs : List α} {t : Tree} {w : Finset α} (h : present xs t w = false) :
    read xs t w = 0 := by
  induction xs generalizing t with
  | nil => cases t <;> simp_all [read,terminal,present]
  | cons _ _ ih => exact ih h

theorem index_lt {xs : List α} {t : Tree} {w : Finset α} (h : present xs t w = true) :
    indexOfWord xs t w < leafCount t := by
  induction xs generalizing t with
  | nil => cases t <;> simp_all [present,indexOfWord,leafCount]
  | cons x xs ih =>
    cases t with
    | absent => simp [no_entry] at h
    | value _ => simp [present,child,no_entry] at h
    | fork l r =>
      by_cases m : x ∈ w <;> simp [m,present,child,indexOfWord,leafCount] at h ⊢
      · have u := ih h
        omega
      · have u := ih h
        omega

theorem indexed {xs : List α} {t : Tree} {w : Finset α} (h : present xs t w = true) :
    (entries t)[indexOfWord xs t w]? = some (read xs t w) := by
  induction xs generalizing t with
  | nil => cases t <;> simp_all [present,indexOfWord,entries,read,terminal]
  | cons x xs ih =>
    cases t with
    | absent => simp [no_entry] at h
    | value _ => simp [present,child,no_entry] at h
    | fork l r =>
      by_cases m : x ∈ w <;> simp [m,present,child,indexOfWord,entries,read] at h ⊢
      · rw [List.getElem?_append_left (by rw [length_entries]; exact index_lt h)]
        exact ih h
      · rw [List.getElem?_append_right (by rw [length_entries]; omega),length_entries,
          Nat.add_sub_cancel_left]
        exact ih h

/-- The first differing site is occupied by u. -/
noncomputable def earlier : List α → Finset α → Finset α → Prop
  | [], _, _ => False
  | x :: xs, u, v => (x ∈ u ∧ x ∉ v) ∨ ((x ∈ u ↔ x ∈ v) ∧ earlier xs u v)

theorem index_strict {xs : List α} {t : Tree} {u v : Finset α} (a : present xs t u = true)
    (b : present xs t v = true) (e : earlier xs u v) :
    indexOfWord xs t u < indexOfWord xs t v := by
  induction xs generalizing t with
  | nil => simp [earlier] at e
  | cons x xs ih =>
    cases t with
    | absent => simp [no_entry] at a
    | value _ => simp [present,child,no_entry] at a
    | fork l r =>
      by_cases m : x ∈ u <;> by_cases n : x ∈ v <;>
        simp [m,n,earlier,present,child,indexOfWord] at a b e ⊢
      · exact ih a b e
      · exact (index_lt a).trans_le (Nat.le_add_right _ _)
      · exact ih a b e

end Kagome.Local29
