import Kagome.Span.Products
import Mathlib.Data.Finset.Max

/-! Constants, linear forms, and contraction of a zero-distance terminal pair. -/
set_option autoImplicit false
namespace Kagome.Span
open Finset Kagome.Disk

variable {V : Type} [Fintype V] {G : Net V} {D S : Finset V}
  {n : ℕ} {p q : Func V}

def Represents (G : Net V) (D : Finset V) (n : ℕ) (p : Func V) : Prop :=
  ∃ q, Built G n q ∧ ∀ z, Zone D z → p z = q z

theorem constantCase (G : Net V) (D : Finset V) (hp : Hom 0 p) : Represents G D 0 p := by
  let b : Block V := ⟨Empty, inferInstance, fun i => nomatch i⟩
  have len : b.size = 0 := by simp [b,Block.size]
  have fit : Fits G b := by intro x y k _; simp [b,Block.charge]
  refine ⟨_, Built.term b len fit (p 0), ?_⟩
  intro z _
  simpa [b,Block.value] using hp.dep_zero rfl z 0

omit [Fintype V] in
theorem linearForm (hp : Hom n p) (hn : n = 1) :
    ∃ l : Vec V →ₗ[ℂ] ℂ, ∀ z, p z = l z := by
  induction hp with
  | zero _ => exact ⟨0,fun _ => rfl⟩
  | const _ => omega
  | add _ _ i j =>
    obtain ⟨l,el⟩ := i hn
    obtain ⟨m,em⟩ := j hn
    exact ⟨l+m, fun z => by simp [el,em]⟩
  | @mul n q l hq _ =>
    refine ⟨q 0 • l, fun z => ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, hq.dep_zero (by omega : n = 0) z 0, mul_comm]

theorem builtSum {I : Type} (s : Finset I) (f : I → Func V)
    (h : ∀ i ∈ s, Built G n (f i)) : Built G n (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Built.zero (G := G) (n := n))
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable [DecidableEq V] {u v : V}

theorem basisSum (z : Vec V) : ∑ i, z i • atom i = z := by
  funext j
  simp [sum_apply, atom, mul_ite]

theorem linearCase (sym : Sym G) (dis : Distinct G D) (hp : Hom 1 p) :
    Represents G D 1 p := by
  obtain ⟨l,hl⟩ := linearForm hp rfl
  let f (i : V) (z : Vec V) := l (atom i) * cutForm (component G i) z
  have hi (i : V) (_h : i ∈ D) : Built G 1 (f i) := by
    let b : Block V := ⟨Unit,inferInstance,fun _ => component G i⟩
    have len : b.size = 1 := by simp [b,Block.size]
    have fit : Fits G b := by
      intro x y k e
      simp only [b,Block.charge,Fintype.sum_unique,cost]
      split
      · omega
      · rename_i h
        by_contra! bad
        have hk : k = 0 := by omega
        subst k
        exact h (zeroPreserves sym (singleStep e) i)
    simpa only [b, Block.value, Fintype.prod_unique] using Built.term b len fit (l (atom i))
  refine ⟨_,builtSum D f hi,fun z hz => ?_⟩
  rw [hl]
  calc
    _ = l (∑ i, z i • atom i) := by rw [basisSum]
    _ = ∑ i ∈ D, f i z := by
      rw [map_sum, ← Finset.sum_subset (subset_univ D)
        (fun i _ hn => show l (z i • atom i) = 0 by simp [hz.2 i hn])]
      apply sum_congr rfl
      intro i h
      unfold f
      rw [markValue dis h hz,map_smul,smul_eq_mul,mul_comm]

theorem zeroMove (h : Admits G D p) (hu : u ∈ D) (hv : v ∈ D)
    (w : Walk G u v 0) {z : Vec V} (hz : Zone D z) :
    p z = p (z + z u • diff u v) := by
  simpa using (h hu hv w z hz).constant 0 (z u)

/-- Contraction implemented by moving one coordinate into another. The
lower-degree call can use a smaller terminal set without changing V. -/
theorem merge (h : Admits G D p) (hu : u ∈ D) (hv : v ∈ D) (ne : u ≠ v)
    (w : Walk G u v 0) (small : Represents G (D.erase u) n p) : Represents G D n p := by
  obtain ⟨q,hq,eq⟩ := small
  refine ⟨q,hq,fun z hz => ?_⟩
  have zm : Zone (D.erase u) (z + z u • diff u v) :=
    eraseZone (hz.shift (diff_zone hu hv) _) (by simp [diff,atom,ne])
  exact (zeroMove h hu hv w hz).trans ((eq _ zm).trans
    (zeroMove (hq.admits D) hu hv w hz).symm)

end Kagome.Span
