import Kagome.Span.Division

/-! Spending two degrees on each pair, including at exceptional base points.
Interpolate along a line to a known nonzero point of the restriction. -/
set_option autoImplicit false
namespace Kagome.Span
open Kagome.Disk Finset Polynomial
local instance : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective

variable {V : Type*} [Fintype V] [DecidableEq V]
  {S : Finset V} {u v : V} {n m k : ℕ} {p q : Func V}

omit [Fintype V] [DecidableEq V] in
theorem sampleNonzero (hp : Hom n p) {z y : Vec V} (hy : p y ≠ 0) (m : ℕ) :
    ∃ s : Finset ℂ, s.card = m+1 ∧ ∀ t ∈ s, p (z + t • (y-z)) ≠ 0 := by
  obtain ⟨P,_,e⟩ := hp.line z (y-z)
  have nz : P ≠ 0 := by
    intro he
    have h := e 1
    rw [he, eval_zero] at h
    exact hy (by simpa only [one_smul, add_sub_cancel] using h.symm)
  obtain ⟨s,sub,card⟩ := P.roots.toFinset.finite_toSet.infinite_compl.exists_subset_card_eq (m+1)
  refine ⟨s,card,?_⟩
  intro t ht bad
  apply sub ht
  exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (show P.eval t = 0 from (e t).trans bad))

theorem denseCap (hp : Hom n p) (hq : Hom m q) (nz : ∃ y, Zone S y ∧ p y ≠ 0)
    (good : ∀ z, Zone S z → p z ≠ 0 → Line k (fun t => q (z + t • diff u v))) :
    Cap S q u v k := by
  intro z hz
  obtain ⟨y,hy,ny⟩ := nz
  obtain ⟨s,hs,ok⟩ := sampleNonzero (z := z) hp ny m
  have hd : Zone S (y-z) := by simpa using hy.shift hz (-1)
  let g := fun a t : ℂ => q ((z + a • (y-z)) + t • diff u v) * weight s a 0
  have eq : (fun t : ℂ => q (z + t • diff u v)) = fun t => ∑ a ∈ s, g a t := by
    funext t
    have h := (hq.line (z + t • diff u v) (y-z)).recover hs 0
    simp only [zero_smul, add_zero] at h
    apply h.trans
    exact Finset.sum_congr rfl (fun a _ => by dsimp [g]; rw [add_right_comm])
  rw [eq]
  apply lineSum s g
  intro a ha
  exact (good _ (hz.shift hd a) (ok a ha)).mul (lineConst 0 _)

theorem spendAt (hq : Hom m q) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v)
    (factor : ∀ z, Zone S z → p z = (∏ i ∈ S, z i) * q z)
    (cap : Cap S p u v k) {z : Vec V} (hz : Zone S z) (nz : p z ≠ 0) :
    2 ≤ k ∧ Line (k-2) (fun t => q (z + t • diff u v)) := by
  obtain ⟨P,le,ep⟩ := cap z hz
  obtain ⟨Q,_,eq⟩ := hq.line z (diff u v)
  let L (i : V) : ℂ[X] := C (diff u v i) * X + C (z i)
  have ev (i : V) (t : ℂ) : (L i).eval t = (z + t • diff u v) i := by
    simp only [L, eval_add, eval_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have ident : P = (∏ i ∈ S, L i) * Q := by
    apply Polynomial.funext
    intro t
    have prodEval : eval t (∏ i ∈ S, L i) = ∏ i ∈ S, eval t (L i) := map_prod (evalRingHom t) L S
    rw [ep, eval_mul, prodEval, eq]
    simp only [ev, factor _ (hz.shift (diff_zone hu hv) t)]
  have nonzero : P ≠ 0 := by
    intro h
    have he := ep 0
    exact nz (by simpa [h] using he.symm)
  rw [ident] at nonzero le
  obtain ⟨nl,nq⟩ := mul_ne_zero_iff.mp nonzero
  rw [natDegree_mul nl nq, natDegree_prod _ _ (Finset.prod_ne_zero_iff.mp nl)] at le
  have cost : 2 ≤ ∑ i ∈ S, (L i).natDegree := by
    have a : (L u).natDegree = 1 := natDegree_eq_one.mpr
      ⟨diff u v u, by simp [diff, atom, ne], z u, rfl⟩
    have b : (L v).natDegree = 1 := natDegree_eq_one.mpr
      ⟨diff u v v, by simp [diff, atom, ne.symm], z v, rfl⟩
    have sub : ({u,v} : Finset V) ⊆ S := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have low := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (L i).natDegree)
      sub (fun _ _ _ => Nat.zero_le _)
    simpa [ne,a,b] using low
  exact ⟨by omega, Q, by omega, eq⟩

theorem spendPair (hp : Hom n p) (hq : Hom m q) (hu : u ∈ S) (hv : v ∈ S)
    (ne : u ≠ v) (nz : ∃ y, Zone S y ∧ p y ≠ 0)
    (factor : ∀ z, Zone S z → p z = (∏ i ∈ S, z i) * q z) (cap : Cap S p u v k) :
    2 ≤ k ∧ Cap S q u v (k-2) := by
  obtain ⟨y,hy,ny⟩ := nz
  exact ⟨(spendAt hq hu hv ne factor cap hy ny).1, denseCap hp hq ⟨y,hy,ny⟩
    fun _ hz nz' => (spendAt hq hu hv ne factor cap hz nz').2⟩

end Kagome.Span
