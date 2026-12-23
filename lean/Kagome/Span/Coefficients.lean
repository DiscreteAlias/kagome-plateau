import Kagome.Span.Converse

/-! Work directly with coefficients on lists of occupied edges indexed
by a finite slot type. Repeated edges have coefficient zero. The triangle
equation sums the three replacements at a single slot. -/
set_option autoImplicit false
namespace Kagome.Span
open Kagome.Disk Finset Function

variable {V E F I : Type} [DecidableEq I]

structure CoeffEq (P : Patch V E F) (a : (I → E) → ℂ) : Prop where
  symmetric : ∀ w (σ : Equiv.Perm I), a (w ∘ σ) = a w
  repeated : ∀ w i j, i ≠ j → w i = w j → a w = 0
  cancel : ∀ w i f, a (update w i (P.a f)) + a (update w i (P.b f)) +
    a (update w i (P.c f)) = 0

variable [Fintype I] [Fintype E] [DecidableEq E] {P : Patch V E F}
  {B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ} {a : (I → E) → ℂ}

noncomputable def extendWords (a : (I → E) → ℂ) :
    MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ :=
  ∑ w : I → E, a w •
    (MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap (fun i => LinearMap.proj (w i))

theorem onAtoms (a : (I → E) → ℂ) (w : I → E) : extendWords a (atom ∘ w) = a w := by
  rw [extendWords,MultilinearMap.sum_apply]
  change (∑ r : I → E, a r * ∏ i, atom (w i) (r i)) = a w
  rw [sum_eq_single_of_mem w (mem_univ _)]
  · simp [atom]
  · intro r _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [prod_eq_zero (mem_univ i) (by simp [atom,hi]),mul_zero]

theorem onBasis {C : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ}
    (h : ∀ w : I → E, B (atom ∘ w) = C (atom ∘ w)) : B = C := by
  ext x
  have hi := B.map_sum (α := fun _ => E) (fun i j => (x i) j • atom j)
  have hj := C.map_sum (α := fun _ => E) (fun i j => (x i) j • atom j)
  simp only [basisSum] at hi hj
  rw [hi,hj]
  apply sum_congr rfl
  intro w _
  rw [B.map_smul_univ (fun i => x i (w i)) (fun i => atom (w i)),
      C.map_smul_univ (fun i => x i (w i)) (fun i => atom (w i))]
  exact congrArg (_ • ·) (h w)

/-- Expand only the free slots, keeping arbitrary specified vectors fixed. -/
theorem freeze (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ) (s : Finset I) (e : E)
    (x : I → E → ℂ) (h : ∀ w : I → E, B (fun i => if i ∈ s then x i else atom (w i)) = 0) :
    B x = 0 := by
  let v := fun i d => if i ∈ s then x i else atom d
  let c := fun i d => if i ∈ s then atom e d else x i d
  have eq (i : I) : (∑ d, c i d • v i d) = x i := by
    by_cases hi : i ∈ s
    · simp [v,c,hi,atom,ite_smul]
    · simpa only [c,v,if_neg hi] using basisSum (x i)
  have t := B.map_sum (α := fun _ => E) (fun i d => c i d • v i d)
  simp only [eq] at t
  rw [t]
  apply sum_eq_zero
  intro w _
  rw [B.map_smul_univ (fun i => c i (w i)) (fun i => v i (w i))]
  exact smul_eq_zero_of_right _ (h w)

omit [Fintype I] [Fintype E] in
theorem readWords (eqs : FaceEquations P B) : CoeffEq P (fun w => B (atom ∘ w)) := by
  refine ⟨fun w σ => eqs.symmetric (atom ∘ w) σ,?_,?_⟩
  · intro w i j ne ij
    exact eqs.squareFree _ i j (w i) ne rfl (congrArg atom ij.symm)
  · intro w i f
    simp only [comp_update,← MultilinearMap.map_update_add]
    exact eqs.boundary _ i f (update_self _ _ _)

theorem liftWords (h : CoeffEq P a) : FaceEquations P (extendWords a) := by
  constructor
  · intro x σ
    have he : MultilinearMap.domDomCongr σ (extendWords a) = extendWords a := by
      apply onBasis
      intro w
      change extendWords a (atom ∘ (w ∘ σ)) = _
      rw [onAtoms,onAtoms,h.symmetric]
    exact congrArg (fun B => B x) he
  · intro x i j e ne hi hj
    apply freeze _ {i,j} e
    intro w
    let u (k : I) := if k ∈ ({i,j} : Finset I) then e else w k
    have eq : (fun k => if k ∈ ({i,j} : Finset I) then x k else atom (w k)) = atom ∘ u := by
      funext k
      by_cases hk : k ∈ ({i,j} : Finset I)
      · simp only [if_pos hk,comp_apply,u]
        rcases (show k = i ∨ k = j by simpa using hk) with rfl | rfl <;> assumption
      · simp only [comp_apply,u,if_neg hk]
    rw [eq,onAtoms]
    exact h.repeated u i j ne (by simp [u])
  · intro x i f hi
    apply freeze _ {i} (P.a f)
    intro w
    have eq : (fun k => if k ∈ ({i} : Finset I) then x k else atom (w k)) =
        update (atom ∘ w) i (x i) := by
      funext k
      by_cases hk : k = i <;> simp [update_apply,hk]
    rw [eq,hi,MultilinearMap.map_update_add,MultilinearMap.map_update_add]
    simp only [← comp_update,onAtoms]
    exact h.cancel w i f

theorem gridWordSupport {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (w : I → Grid.Edge m n) :
    (∃ a : (I → Grid.Edge m n) → ℂ, CoeffEq (Grid.grid m n) a ∧ a w ≠ 0) ↔
      ∃ routes, Routing (Grid.grid m n) w routes := by
  rw [← Grid.gridSupport hm hn w]
  constructor
  · rintro ⟨a,h,nz⟩
    exact ⟨extendWords a,liftWords h, by change extendWords a (atom ∘ w) ≠ 0; rwa [onAtoms]⟩
  · rintro ⟨B,h,nz⟩
    exact ⟨_,readWords h,nz⟩

end Kagome.Span
