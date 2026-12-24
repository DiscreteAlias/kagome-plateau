import Kagome.Certificate.Join
import Kagome.Certificate.Neighbours

/-! Every allowed word has an index and every index has a word.
The characterization is in terms of the original physical bonds. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Local29
open Variational Finset

variable {xs : List Site} {x : Site} {t : Tree} {w : Word} {m k : ℕ}

theorem skip_insert (a : x ∉ xs) (t : Tree) (w : Word) :
    present xs t (insert x w) = present xs t w ∧
    indexOfWord xs t (insert x w) = indexOfWord xs t w := by
  induction xs generalizing t with
  | nil => cases t <;> exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    obtain ⟨d,n⟩ := not_or.mp (mt List.mem_cons.mpr a)
    cases t <;> by_cases e : y ∈ w <;>
      simp [present,indexOfWord,child,Ne.symm d,e,(ih n _).1,(ih n _).2]

theorem none_left (a : emptyNode t = true) : t = .absent := by
  cases t <;> simp_all [emptyNode]

theorem branches (a : testShape ((x::xs).map row) t m k = true) :
    ((!tip t) = true ∧ testShape (xs.map row) (child false t) m k = true) ∧
    (if k == 0 || m.testBit (bit x) then emptyNode (child true t)
     else testShape (xs.map row) (child true t) (m ||| mask x) (k-1)) = true :=
  (branch ..).mp a

theorem allowed_iff (nd : xs.Nodup) (s : xs.toFinset ⊆ patch29)
    (a : testShape (xs.map row) t m k = true) (sub : w ⊆ xs.toFinset) :
    present xs t w = true ↔ eligible w m k := by
  induction xs generalizing t w m k with
  | nil =>
    have z : w = ∅ := by simpa using sub
    subst w
    cases t <;> cases k <;> simp_all [testShape,eligible,present,tip,emptyNode]
  | cons x xs ih =>
    obtain ⟨d,nd'⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at s sub
    obtain ⟨sx,s'⟩ := insert_subset_iff.mp s
    obtain ⟨⟨_,l⟩,r⟩ := branches a
    by_cases e : x ∈ w
    · let v := w.erase x
      have dv : x ∉ v := notMem_erase _ _
      have sv : v ⊆ xs.toFinset := by
        intro y u
        exact (mem_insert.mp (sub (mem_erase.mp u).2)).resolve_left (mem_erase.mp u).1
      have id : w = insert x v := (insert_erase e).symm
      rw [id,present,decide_eq_true (mem_insert_self x v),(skip_insert d _ v).1,
        include_site sx (sv.trans s') dv]
      split at r
      · rename_i b
        rw [none_left r,no_entry]
        simp only [Bool.or_eq_true,beq_iff_eq] at b
        rcases b with b|b <;> simp [b]
      · rename_i b
        simp only [Bool.or_eq_true,beq_iff_eq,not_or,Bool.not_eq_true] at b
        rw [ih nd' s' r sv]
        simp [b]
    · have sv : w ⊆ xs.toFinset := by
        intro y u
        exact (mem_insert.mp (sub u)).resolve_left (fun h => e (h ▸ u))
      rw [present,decide_eq_false e]
      exact ih nd' s' l sv

theorem exists_word (nd : xs.Nodup) (a : testShape (xs.map row) t m k = true)
    (n : ℕ) (hn : n < leafCount t) :
    ∃ w : Word, w ⊆ xs.toFinset ∧ present xs t w = true ∧ indexOfWord xs t w = n := by
  induction xs generalizing t m k n with
  | nil =>
    cases t with
    | absent => simp [leafCount] at hn
    | value z =>
      have h : n = 0 := by simpa [leafCount] using hn
      exact ⟨∅,empty_subset _,rfl,h.symm⟩
    | fork l r => simp [testShape,tip,emptyNode] at a
  | cons x xs ih =>
    obtain ⟨d,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨⟨u,l⟩,r⟩ := branches a
    cases t with
    | absent => simp [leafCount] at hn
    | value z => simp [tip] at u
    | fork lo hi =>
      rw [leafCount] at hn
      rw [List.toFinset_cons]
      by_cases p : n < leafCount hi
      · split at r
        · have z : hi = .absent := none_left r
          simp [z,leafCount] at p
        · obtain ⟨v,s,hv,iv⟩ := ih nd' r n p
          change present xs hi v = true at hv
          change indexOfWord xs hi v = n at iv
          refine ⟨insert x v,insert_subset_insert x s,?_,?_⟩
          · simp [present,child,(skip_insert d _ v).1,hv]
          · simp [indexOfWord,(skip_insert d _ v).2,iv]
      · obtain ⟨v,s,hv,iv⟩ := ih nd' l (n-leafCount hi) (by change _ < leafCount lo; omega)
        have out : x ∉ v := fun e => d (List.mem_toFinset.mp (s e))
        change present xs lo v = true at hv
        change indexOfWord xs lo v = n-leafCount hi at iv
        refine ⟨v,s.trans (subset_insert _ _),?_,?_⟩
        · simp [present,child,out,hv]
        · simp only [indexOfWord,if_neg out,iv]
          omega

theorem compare_words (xs : List Site) (u v : Word) :
    (∀ i ∈ xs, i ∈ u ↔ i ∈ v) ∨ earlier xs u v ∨ earlier xs v u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases a : x ∈ u <;> by_cases b : x ∈ v <;>
      simp [earlier,a,b] <;> simpa using ih

theorem unique_index {u v : Word} (l : u ⊆ xs.toFinset) (r : v ⊆ xs.toFinset)
    (a : present xs t u = true) (b : present xs t v = true)
    (h : indexOfWord xs t u = indexOfWord xs t v) : u = v := by
  rcases compare_words xs u v with e|e|e
  · ext i
    exact ⟨fun m => (e i (List.mem_toFinset.mp (l m))).mp m,
           fun m => (e i (List.mem_toFinset.mp (r m))).mpr m⟩
  · exact ((index_strict a b e).ne h).elim
  · exact ((index_strict b a e).ne h.symm).elim

end Kagome.Local29
