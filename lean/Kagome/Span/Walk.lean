import Kagome.Span.Drop

/-! Edge constraints carry natural costs. Initial graph edges cost one.
After peeling the factors at a support, spent edges cost zero. Vertices
stay in the same ambient space. Walks of cost zero implement contraction. -/
set_option autoImplicit false
namespace Kagome.Span
open Finset Kagome.Disk

abbrev Net (V : Type) := V → V → ℕ → Prop

variable {V : Type} {G : Net V} {x y z : V} {a b n : ℕ}

def Sym (G : Net V) : Prop := ∀ ⦃x y k⦄, G x y k → G y x k

inductive Walk (G : Net V) (x : V) : V → ℕ → Prop where
  | here : Walk G x x 0
  | step {y z : V} {a b : ℕ} : Walk G x y a → G y z b → Walk G x z (a+b)

theorem singleStep (h : G x y n) : Walk G x y n := by
  simpa using Walk.step (.here : Walk G x x 0) h

theorem Walk.cat (h : Walk G x y a) (k : Walk G y z b) : Walk G x z (a+b) := by
  induction k with
  | here => simpa
  | step _ e ih => rw [← Nat.add_assoc]; exact ih.step e

theorem Walk.rev (h : Walk G x y a) (sym : Sym G) : Walk G y x a := by
  induction h with
  | here => exact .here
  | step _ e ih => rw [Nat.add_comm]; exact (singleStep (sym e)).cat ih

theorem Walk.preZero (h : Walk G x y 0) (k : Walk G y z b) : Walk G x z b := by
  simpa using h.cat k

def Distinct (G : Net V) (D : Finset V) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, Walk G x y 0 → x = y

def hit (G : Net V) (S : Finset V) (x : V) : Prop :=
  ∃ i ∈ S, Walk G i x 0

noncomputable def component (G : Net V) (i x : V) : Bool := by
  classical
  exact decide (Walk G i x 0)

theorem component_iff : component G x y = true ↔ Walk G x y 0 := by
  classical
  simp [component]

theorem zeroPreserves (sym : Sym G) (h : Walk G x y 0) (i : V) :
    component G i x = component G i y := by
  apply Bool.eq_iff_iff.mpr
  rw [component_iff, component_iff]
  exact ⟨fun w => w.cat h, fun w => w.cat (h.rev sym)⟩

def cost (A : V → Bool) (x y : V) : ℕ := if A x = A y then 0 else 1

noncomputable def toll (G : Net V) (S : Finset V) (x y : V) : ℕ :=
  ∑ i ∈ S, cost (component G i) x y

noncomputable def outside (G : Net V) (S : Finset V) (x : V) : ℕ := by
  classical
  exact if hit G S x then 0 else 1

variable {D S : Finset V}

theorem tollSym (G : Net V) (S : Finset V) (x y : V) : toll G S x y = toll G S y x := by
  simp only [toll, cost, @eq_comm Bool _ (component G _ y)]

theorem outsideHit (h : hit G S x) : outside G S x = 0 := by
  simp [outside,h]

theorem outsideMiss (h : ¬hit G S x) : outside G S x = 1 := by
  simp [outside,h]

theorem componentsAt (sym : Sym G) (dis : Distinct G S) (x : V) :
    (∑ i ∈ S, if component G i x then 1 else 0) + outside G S x ≤ 1 := by
  by_cases h : hit G S x
  · rw [outsideHit h]
    obtain ⟨j,hj,w⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [component_iff.mpr w]
    intro i hi ne
    have no : ¬component G i x = true := fun e =>
      ne (dis i hi j hj ((component_iff.mp e).cat (w.rev sym)))
    rw [if_neg no]
  · rw [outsideMiss h]
    have miss (i : V) (hi : i ∈ S) : (if component G i x then 1 else 0) = 0 :=
      if_neg (fun a => h ⟨i,hi,component_iff.mp a⟩)
    rw [Finset.sum_eq_zero miss]

/-- Each endpoint belongs to at most one selected zero-cost component. -/
theorem tollBound (sym : Sym G) (dis : Distinct G S) (x y : V) :
    outside G S x + toll G S x y + outside G S y ≤ 2 := by
  have h : toll G S x y ≤
      ∑ i ∈ S, ((if component G i x then 1 else 0) + (if component G i y then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro i _
    unfold cost
    cases component G i x <;> cases component G i y <;> decide
  rw [sum_add_distrib] at h
  have := componentsAt sym dis x
  have h' := componentsAt sym dis y
  omega

def reduced (G : Net V) (S : Finset V) : Net V :=
  fun x y k => G x y (k + toll G S x y)

theorem reducedSym (sym : Sym G) (S : Finset V) : Sym (reduced G S) := by
  intro x y k h
  unfold reduced
  rw [tollSym G S y x]
  exact sym h

variable [Fintype V] [DecidableEq V] {p q : Func V}

def Admits (G : Net V) (D : Finset V) (p : Func V) : Prop :=
  ∀ ⦃u v k⦄, u ∈ D → v ∈ D → Walk G u v k → Cap D p u v k

theorem Admits.restrict (hp : Admits G D p) (sub : S ⊆ D) : Admits G S p :=
  fun _ _ _ hu hv w z hz => hp (sub hu) (sub hv) w z (hz.up sub)

def Spends (G : Net V) (S : Finset V) (q : Func V) : Prop :=
  ∀ ⦃u v k⦄, u ∈ S → v ∈ S → u ≠ v → Walk G u v k → 2 ≤ k ∧ Cap S q u v (k-2)

theorem tollPaid (sym : Sym G) (dis : Distinct G S) (pay : Spends G S q) (e : G x y n) :
    toll G S x y ≤ n := by
  have h := tollBound sym dis x y
  by_cases zero : n = 0
  · subst n
    simp [toll, cost, zeroPreserves sym (singleStep e)]
  by_cases hx : hit G S x
  · by_cases hy : hit G S y
    · obtain ⟨u,hu,ux⟩ := hx
      obtain ⟨v,hv,vy⟩ := hy
      by_cases eq : u = v
      · subst v
        have w := (ux.rev sym).cat vy
        simp [toll, cost, zeroPreserves sym w]
      · have hpath : Walk G u v n := (ux.preZero (singleStep e)).cat (vy.rev sym)
        have := (pay hu hv eq hpath).1
        omega
    · rw [outsideMiss hy] at h
      omega
  · rw [outsideMiss hx] at h
    omega

/-- At a walk prefix, v is the last mark at which we settled the account.
The unfinished suffix has old length b. At an unmarked endpoint there can
be one unmatched free edge, represented by outside = 1. -/
theorem prefixBound (sym : Sym G) (dis : Distinct G S) (pay : Spends G S q)
    {u : V} (hu : u ∈ S) (w : Walk (reduced G S) u x n) :
    ∃ v ∈ S, ∃ a b, Cap S q u v a ∧ Walk G v x b ∧ a+b ≤ n + outside G S x := by
  induction w with
  | here => exact ⟨u,hu,0,0,capSelf _ _ _ _,.here,Nat.zero_le _⟩
  | @step x y n k _ e ih =>
    obtain ⟨v,hv,a,b,hcap,hpath,hle⟩ := ih
    have ext := hpath.step (show G x y (k + toll G S x y) from e)
    have price := tollBound sym dis x y
    by_cases inside : hit G S y
    · obtain ⟨r,hr,ry⟩ := inside
      by_cases vr : v = r
      · subst r
        have settle : outside G S x ≤ b := by
          by_cases bz : b = 0
          · subst b
            exact le_of_eq (outsideHit ⟨v,hv,hpath⟩)
          · have := componentsAt sym dis x
            omega
        exact ⟨v,hv,a,0,hcap,ry,by omega⟩
      · have whole := ext.cat (ry.rev sym)
        obtain ⟨ge,c⟩ := pay hv hr vr whole
        exact ⟨r,hr,_,0,hcap.join c hu hv hr,ry,by omega⟩
    · rw [outsideMiss inside] at price ⊢
      exact ⟨v,hv,a,_,hcap,ext,by omega⟩

theorem reducedAdmits (sym : Sym G) (dis : Distinct G S) (pay : Spends G S q) :
    Admits (reduced G S) S q := by
  intro u x n hu hx w
  obtain ⟨v,hv,a,b,hcap,hpath,hle⟩ := prefixBound sym dis pay hu w
  rw [outsideHit (show hit G S x from ⟨x,hx,.here⟩)] at hle
  by_cases ne : v = x
  · subst v
    exact hcap.weaken (by omega)
  · obtain ⟨_,c⟩ := pay hv hx ne hpath
    exact (hcap.join c hu hv hx).weaken (by omega)

end Kagome.Span
