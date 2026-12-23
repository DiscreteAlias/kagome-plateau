import Kagome.Span.Space
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators

/-! Genuine univariate polynomial bounds at all base points. Interpolation
gives subadditivity along a sum of directions without formal differentiation. -/
set_option autoImplicit false
namespace Kagome.Span
open Kagome.Disk Finset Polynomial

local instance : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective

def Line (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ q : ℂ[X], q.natDegree ≤ n ∧ ∀ t, q.eval t = f t

variable {n m : ℕ} {f g : ℂ → ℂ}

theorem Line.weaken (h : Line n f) (le : n ≤ m) : Line m f := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp.trans le,e⟩

theorem lineConst (n : ℕ) (c : ℂ) : Line n (fun _ => c) :=
  ⟨C c, by simp, fun _ => eval_C⟩

theorem Line.constant (h : Line 0 f) (u v : ℂ) : f u = f v := by
  obtain ⟨p,hp,e⟩ := h
  rw [← e, ← e, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
  simp

theorem Line.add (h : Line n f) (k : Line n g) : Line n (fun t => f t + g t) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  exact ⟨p+q,natDegree_add_le_of_degree_le hp hq, fun t => by simp [ep,eq]⟩

theorem Line.sub (h : Line n f) (k : Line n g) : Line n (fun t => f t - g t) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  exact ⟨p-q,(natDegree_sub_le p q).trans (max_le hp hq), fun t => by simp [ep,eq]⟩

theorem Line.mul (h : Line n f) (k : Line m g) : Line (n+m) (fun t => f t * g t) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq), fun t => by simp [ep,eq]⟩

theorem lineAffine (a b : ℂ) : Line 1 (fun t => a + t * b) :=
  ⟨C a + X * C b, natDegree_add_le_of_degree_le (by simp)
    (natDegree_mul_le.trans (by simp)), fun t => by simp; exact mul_comm _ _⟩

theorem lineSum {K : Type*} (s : Finset K) (g : K → ℂ → ℂ)
    (h : ∀ i ∈ s, Line n (g i)) : Line n (fun t => ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact lineConst _ _
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

variable {V : Type*} {p : Func V}
theorem Hom.line (hp : Hom n p) (z v : Vec V) : Line n (fun t => p (z + t • v)) := by
  induction hp with
  | zero _ => exact lineConst _ 0
  | const c => exact lineConst _ c
  | add _ _ ih jh => exact ih.add jh
  | @mul n q l _ ih =>
    rw [Nat.add_comm]
    simp only [map_add, map_smul, smul_eq_mul]
    exact (lineAffine (l z) (l v)).mul ih

noncomputable def weight (s : Finset ℂ) (a t : ℂ) : ℂ :=
  (Lagrange.basis s id a).eval t

theorem weightLine {s : Finset ℂ} (hs : s.card = n+1) {a : ℂ} (ha : a ∈ s) :
    Line n (weight s a) := by
  refine ⟨Lagrange.basis s id a, ?_, fun _ => rfl⟩
  rw [natDegree_le_iff_degree_le, Lagrange.degree_basis (Set.injOn_id (s : Set ℂ)) ha, hs]
  simp

theorem Line.recover (h : Line n f) {s : Finset ℂ} (hs : s.card = n+1) (t : ℂ) :
    f t = ∑ a ∈ s, f a * weight s a t := by
  obtain ⟨p,hp,ep⟩ := h
  have hl : p.degree < (s.card : WithBot ℕ) := by
    rw [hs]
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hp)
      (by exact_mod_cast Nat.lt_succ_self n)
  have eq := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate (Set.injOn_id (s : Set ℂ)) hl)
  simpa only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C, id_eq,
    weight, ep] using eq

variable [Fintype V] [DecidableEq V] {D : Finset V} {u v w : V}

def Cap (D : Finset V) (p : Func V) (u v : V) (n : ℕ) : Prop :=
  ∀ z, Zone D z → Line n (fun t => p (z + t • diff u v))

theorem capSelf (D : Finset V) (p : Func V) (u : V) (n : ℕ) : Cap D p u u n := by
  intro z _
  simp only [diff, sub_self, smul_zero, add_zero]
  exact lineConst _ _

theorem Cap.weaken (h : Cap D p u v n) (le : n ≤ m) : Cap D p u v m :=
  fun z hz => (h z hz).weaken le

theorem Cap.join (h : Cap D p u v n) (k : Cap D p v w m)
    (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D) : Cap D p u w (n+m) := by
  classical
  intro z hz
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ℂ (m+1)
  let g := fun a t : ℂ => p ((z + a • diff v w) + t • diff u v) * weight s a t
  have hg : Line (n+m) (fun t => ∑ a ∈ s, g a t) := by
    apply lineSum s g
    intro a ha
    exact (h _ (hz.shift (diff_zone hv hw) a)).mul (weightLine hs ha)
  have eq : (fun t : ℂ => p (z + t • diff u w)) = fun t => ∑ a ∈ s, g a t := by
    funext t
    have he : z + t • diff u w = z + t • diff u v + t • diff v w := by
      unfold diff
      module
    rw [he, (k _ (hz.shift (diff_zone hu hv) t)).recover hs t]
    exact Finset.sum_congr rfl (fun a _ => by dsimp [g]; rw [add_right_comm])
  rw [eq]
  exact hg

end Kagome.Span
