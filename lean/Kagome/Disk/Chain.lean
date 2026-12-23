import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-!
An elementary finite degree-two argument. A chain records distinct vertices
at indices 0 through n. The extra values of its indexing function are ignored.
Take a longest chain through a specified vertex, so it cannot live entirely
in a different component. The graph need not be connected.
-/

set_option autoImplicit false

namespace Kagome.Disk

structure Chain (X : Type*) where
  n : ℕ
  node : ℕ → X
  inj : ∀ i j, i ≤ n → j ≤ n → node i = node j → i = j

variable {X : Type*} {R : X → X → Prop} {x : X}

def Chain.has (p : Chain X) (y : X) : Prop := ∃ i ≤ p.n, p.node i = y

def Chain.walk (p : Chain X) (S : X → X → Prop) : Prop :=
  ∀ i < p.n, S (p.node i) (p.node (i+1))

def Longest (S : X → X → Prop) (v : X) (p : Chain X) : Prop :=
  p.has v ∧ p.walk S ∧ ∀ q : Chain X, q.has v → q.walk S → q.n ≤ p.n

def Chain.back (p : Chain X) : Chain X where
  n := p.n
  node i := p.node (p.n-i)
  inj i j hi hj h := by
    have := p.inj _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) h
    omega

def Chain.prepend (p : Chain X) (y : X) (hy : ¬p.has y) : Chain X where
  n := p.n + 1
  node
    | 0 => y
    | i+1 => p.node i
  inj := by
    intro i j hi hj h
    cases i <;> cases j
    · rfl
    · exact False.elim (hy ⟨_, Nat.le_of_succ_le_succ hj, h.symm⟩)
    · exact False.elim (hy ⟨_, Nat.le_of_succ_le_succ hi, h⟩)
    · exact congrArg Nat.succ (p.inj _ _ (Nat.le_of_succ_le_succ hi)
        (Nat.le_of_succ_le_succ hj) h)

theorem chainBound [Fintype X] (p : Chain X) : p.n ≤ Fintype.card X := by
  have h := Fintype.card_le_of_injective (fun i : Fin p.n => p.node i) (by
    intro i j he
    exact Fin.ext (p.inj _ _ i.isLt.le j.isLt.le he))
  simpa only [Fintype.card_fin] using h

theorem longestThrough [Fintype X] (S : X → X → Prop) (v : X) :
    ∃ p, Longest S v p := by
  classical
  let good (n : ℕ) := ∃ p : Chain X, p.n = n ∧ p.has v ∧ p.walk S
  have h0 : good 0 := by
    let q : Chain X := ⟨0, fun _ => v, by intros; omega⟩
    exact ⟨q, rfl, ⟨0, le_rfl, rfl⟩, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  obtain ⟨p, hn, hx, hw⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card X)) h0
  refine ⟨p, hx, hw, ?_⟩
  intro q hq wq
  rw [hn]
  exact Nat.le_findGreatest (P := good) (chainBound q) ⟨q, rfl, hq, wq⟩

variable {p : Chain X}

theorem backLongest (hs : ∀ {u v}, R u v → R v u) (h : Longest R x p) :
    Longest R x p.back := by
  refine ⟨?_, ?_, h.2.2⟩
  · obtain ⟨i, hi, he⟩ := h.1
    refine ⟨p.n-i, Nat.sub_le _ _, ?_⟩
    change p.node (p.n - (p.n - i)) = x
    rwa [Nat.sub_sub_self hi]
  · intro i hi
    change i < p.n at hi
    apply hs
    change R (p.node (p.n - (i+1))) (p.node (p.n - i))
    have he : p.n - i = p.n - (i+1) + 1 := by omega
    rw [he]
    exact h.2.1 _ (by omega)

theorem headClosed (h : Longest R x p) {y : X} (hy : R y (p.node 0)) : p.has y := by
  by_contra bad
  have hw : (p.prepend y bad).walk R := by
    intro i hi
    change i < p.n + 1 at hi
    cases i with
    | zero => exact hy
    | succ j => exact h.2.1 j (Nat.lt_of_succ_lt_succ hi)
  obtain ⟨i, hi, he⟩ := h.1
  exact Nat.not_succ_le_self _ (h.2.2 (p.prepend y bad)
    ⟨i+1, Nat.succ_le_succ hi, he⟩ hw)

/-- Every vertex has at most two different neighbors. -/
structure Sparse (S : X → X → Prop) : Prop where
  symm : ∀ {u v}, S u v → S v u
  irr : ∀ u, ¬ S u u
  cap : ∀ u a b c, S u a → S u b → S u c → a = b ∨ a = c ∨ b = c

theorem interior (s : Sparse R) (w : p.walk R) {i : ℕ} (lo : 0 < i)
    (hi : i < p.n) {y : X} (hy : R (p.node i) y) :
    y = p.node (i-1) ∨ y = p.node (i+1) := by
  have hl := w (i-1) (by omega)
  rw [Nat.sub_add_cancel lo] at hl
  rcases s.cap _ _ _ _ hy (s.symm hl) (w i hi) with a | b | c
  · exact .inl a
  · exact .inr b
  · have := p.inj _ _ (by omega) hi c
    omega

/-- Neither endpoint nor an interior vertex can have a neighbor off the chain. -/
theorem chainClosed (s : Sparse R) (h : Longest R x p)
    {u v : X} (hu : p.has u) (hv : R u v) : p.has v := by
  obtain ⟨i, hi, rfl⟩ := hu
  by_cases hz : i = 0
  · subst i
    exact headClosed h (s.symm hv)
  by_cases he : i = p.n
  · subst i
    have hh : R v (p.back.node 0) := s.symm hv
    obtain ⟨j, _, hj⟩ := headClosed (backLongest s.symm h) hh
    exact ⟨p.n-j, Nat.sub_le _ _, hj⟩
  rcases interior s h.2.1 (by omega : 0 < i) (by omega) hv with a | b
  · exact ⟨i-1, by omega, a.symm⟩
  · exact ⟨i+1, by omega, b.symm⟩

/-- A chord between nonconsecutive indices must be the closing link. -/
theorem chainOrder (s : Sparse R) (w : p.walk R) {i j : ℕ} (hi : i ≤ p.n)
    (hj : j ≤ p.n) (link : R (p.node i) (p.node j)) :
    i+1 = j ∨ j+1 = i ∨
      (1 < p.n ∧ ((i = 0 ∧ j = p.n) ∨ (j = 0 ∧ i = p.n))) := by
  have ne : i ≠ j := by
    rintro rfl
    exact s.irr _ link
  by_cases ci : 0 < i ∧ i < p.n
  · rcases interior s w ci.1 ci.2 link with h | h
    · have := p.inj _ _ hj (by omega) h
      omega
    · have := p.inj _ _ hj (by omega) h
      omega
  by_cases cj : 0 < j ∧ j < p.n
  · rcases interior s w cj.1 cj.2 (s.symm link) with h | h
    · have := p.inj _ _ hi (by omega) h
      omega
    · have := p.inj _ _ hi (by omega) h
      omega
  omega

def Chain.closes (p : Chain X) (S : X → X → Prop) : Prop :=
  1 < p.n ∧ S (p.node 0) (p.node p.n)

/-- Single-neighbor vertices are precisely the ends of a nonclosing chain.
A two-vertex chain is open even though its endpoints are adjacent. -/
theorem endCriterion (s : Sparse R) (h : Longest R x p) (hp : 0 < p.n)
    {i : ℕ} (hi : i ≤ p.n) :
    (∀ y z, R (p.node i) y → R (p.node i) z → y = z) ↔
      (i = 0 ∨ i = p.n) ∧ ¬p.closes R := by
  have last := h.2.1 (p.n-1) (by omega)
  rw [Nat.sub_add_cancel hp] at last
  constructor
  · intro one
    have endpt : i = 0 ∨ i = p.n := by
      by_contra bad
      have prior := h.2.1 (i-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at prior
      have he := one _ _ (s.symm prior) (h.2.1 i (by omega))
      have := p.inj _ _ (by omega) (by omega) he
      omega
    refine ⟨endpt, ?_⟩
    rintro ⟨hn, link⟩
    rcases endpt with hi0 | hin
    · subst i
      have := p.inj _ _ hp le_rfl (one _ _ (h.2.1 0 hp) link)
      omega
    · subst i
      have := p.inj _ _ (Nat.sub_le _ _) (Nat.zero_le _) (one _ _ (s.symm last) (s.symm link))
      omega
  · rintro ⟨he, op⟩ y z hy hz
    have atEnd (j : ℕ) (hj : j ≤ p.n) (hj' : R (p.node i) (p.node j)) :
        i+1 = j ∨ j+1 = i := by
      rcases chainOrder s h.2.1 hi hj hj' with a | b | ⟨hn, ⟨a,b⟩ | ⟨b,a⟩⟩
      · exact .inl a
      · exact .inr b
      · rw [a,b] at hj'
        exact False.elim (op ⟨hn, hj'⟩)
      · rw [a,b] at hj'
        exact False.elim (op ⟨hn, s.symm hj'⟩)
    have hi' : p.has (p.node i) := ⟨i, hi, rfl⟩
    obtain ⟨j, hj, rfl⟩ := chainClosed s h hi' hy
    obtain ⟨k, hk, rfl⟩ := chainClosed s h hi' hz
    have hj' := atEnd _ hj hy
    have hk' := atEnd _ hk hz
    exact congrArg p.node (by omega : j = k)

end Kagome.Disk
