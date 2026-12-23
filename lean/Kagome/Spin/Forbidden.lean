import Kagome.Spin.Uniform

/-! If a physical vector has no amplitude containing any site in D, a
cost-zero constraint is available on each such edge. We retain all ordinary
unit constraints and add the zero constraints, so even partial restrictions
on parallel edges are unambiguous. -/
set_option autoImplicit false
namespace Kagome.Spin
open Kagome.Disk Kagome.Span Finset

variable {V E F I : Type} {P : Patch V E F} {D : Finset E}

def blocked (P : Patch V E F) (D : Finset E) : Net V := fun u v k =>
  unitNet (edges P) u v k ∨
    (k = 0 ∧ ∃ e ∈ D, (P.src e = u ∧ P.dst e = v) ∨ (P.src e = v ∧ P.dst e = u))

theorem blocked_sym (P : Patch V E F) (D : Finset E) : Sym (blocked P D) := by
  rintro x y k (h|⟨rfl,e,he,h⟩)
  · exact .inl (edgesSym P h)
  · exact .inr ⟨rfl,e,he,h.symm⟩

theorem free_cuts {b : Block V} (fit : Fits (blocked P D) b)
    (i : b.slot) (e : E) (he : e ∈ D) : ¬P.cross (b.cuts i) e := by
  have pay := fit (show blocked P D (P.src e) (P.dst e) 0 from
    .inr ⟨rfl,e,he,.inl ⟨rfl,rfl⟩⟩)
  have h := (Finset.single_le_sum (f := fun j => cost (b.cuts j) (P.src e) (P.dst e))
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans pay
  intro bad
  change b.cuts i (P.src e) ≠ b.cuts i (P.dst e) at bad
  simp [cost,bad] at h

variable [Fintype I] [Fintype V]

theorem free_formula {q : Func V} (h : Built (blocked P D) (Fintype.card I) q) :
    ∃ A : Formula (edges P) I q, ∀ t i e, e ∈ D → ¬P.cross (A.cuts t i) e := by
  induction h with
  | zero =>
    refine ⟨⟨Empty,inferInstance,fun _ => 0,(fun t => nomatch t),(fun t => nomatch t),?_⟩,
      fun t => nomatch t⟩
    intro z
    simp
  | term b len fit c =>
    let l : I ≃ b.slot := Fintype.equivOfCardEq len.symm
    have dis : Fits (unitNet (edges P)) b := fun _ _ _ h => fit (.inl h)
    refine ⟨⟨Unit,inferInstance,fun _ => c,fun _ i => b.cuts (l i),?_,?_⟩,
      fun _ i => free_cuts fit (l i)⟩
    · exact fun _ x y xy _ _ ci cj => l.injective ((fits_iff.mp dis) x y xy _ _ ci cj)
    · intro z
      simp only [Fintype.sum_unique]
      exact congrArg (c * ·) (Equiv.prod_comp l (fun j => cutForm (b.cuts j) z)).symm
  | add _ _ ih jh =>
    obtain ⟨A,a⟩ := ih
    obtain ⟨B,b⟩ := jh
    refine ⟨⟨A.terms ⊕ B.terms,inferInstance,Sum.elim A.coeff B.coeff,
      Sum.elim A.cuts B.cuts,?_,?_⟩,?_⟩
    · rintro (j|j)
      · exact A.apart j
      · exact B.apart j
    · intro z
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← A.value, ← B.value]
    · rintro (j|j)
      · exact a j
      · exact b j

variable [DecidableEq I] [Fintype E] [DecidableEq E] {ψ : State E}

omit [Fintype V] in
theorem ignores_site (avoid : Avoids D ψ) {e : E} (he : e ∈ D) (x y : I → E → ℂ)
    (agree : ∀ i d, d ≠ e → x i d = y i d) :
    extendWords (words ψ) x = extendWords (words ψ) y := by
  rw [extendWords,MultilinearMap.sum_apply,MultilinearMap.sum_apply]
  apply sum_congr rfl
  intro w _
  change words ψ w * (∏ i, x i (w i)) = words ψ w * (∏ i, y i (w i))
  by_cases hit : e ∈ occ w
  · have z : words ψ w = 0 := by simp [words,avoid _ _ he hit]
    rw [z,zero_mul,zero_mul]
  · apply congrArg (words ψ w * ·)
    exact prod_congr rfl (fun i _ => agree i _ (fun h => hit (mem_image.mpr ⟨i,mem_univ _,h⟩)))

variable [DecidableEq V]

theorem blocked_caps (ex : ExactFaces P) (h : Cancels P ψ) (avoid : Avoids D ψ)
    (L : Vec V →ₗ[ℂ] (E → ℂ)) (hL : ∀ x, bd P (L (bd P x)) = bd P x) :
    Admits (blocked P D) univ
      (fun z => extendWords (words ψ : (I → E) → ℂ) (fun _ => L z)) := by
  let B := extendWords (words ψ : (I → E) → ℂ)
  have eqs : FaceEquations P B := liftWords (to_coeff h)
  have kill := killsCycle ex eqs
  have one (u v : V) (k : ℕ) (e : blocked P D u v k) :
      Cap univ (fun z => B (fun _ => L z)) u v k := by
    rcases e with ⟨ed,rfl⟩ | ⟨rfl,e,he,side⟩
    · exact edgeCap kill eqs L hL ed
    intro z _
    have ed : bd P (atom e) = diff (P.src e) (P.dst e) := funext (boundaryAtom P e)
    have lift : ∃ c : ℂ, bd P (c • atom e) = diff u v := by
      rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨1,by rw [one_smul,ed]⟩
      · exact ⟨-1,by rw [neg_one_smul,map_neg,ed]; unfold diff; abel⟩
    obtain ⟨c,hc⟩ := lift
    have hd : bd P (L (diff u v)) = bd P (c • atom e) := by rw [← hc,hL]
    have const : (fun t : ℂ => B (fun _ => L (z + t • diff u v))) =
        fun _ => B (fun _ => L z) := by
      funext t
      refine (sameBoundary kill _ (fun _ => L z + t • (c • atom e)) ?_).trans ?_
      · intro i
        rw [map_add,map_smul,map_add,map_add,map_smul,map_smul,hd]
      · apply ignores_site avoid he
        intro i d ne
        simp [atom,ne]
    rw [const]
    exact lineConst _ _
  suffices aux : ∀ u v k, Walk (blocked P D) u v k →
      Cap univ (fun z => B (fun _ => L z)) u v k from fun _ _ _ _ _ w => aux _ _ _ w
  intro u v k w
  induction w with
  | here => exact capSelf _ _ _ _
  | step _ e ih => exact ih.join (one _ _ _ e) (mem_univ _) (mem_univ _) (mem_univ _)

theorem blocked_assignment (ex : ExactFaces P) (h : Cancels P ψ) (avoid : Avoids D ψ)
    (w : I → E) (nz : words ψ w ≠ 0) :
    ∃ a : Assignment P w, ∀ i e, e ∈ D → ¬P.cross (a.cut i) e := by
  let B := extendWords (words ψ : (I → E) → ℂ)
  have eqs : FaceEquations P B := liftWords (to_coeff h)
  have kill := killsCycle ex eqs
  obtain ⟨L,hL⟩ := sectionExists P
  obtain ⟨q,b,hq⟩ :=
    spanning (blocked_sym P D) univ (diagonalHom B L) (blocked_caps ex h avoid L hL)
  obtain ⟨A,free⟩ := free_formula (I := I) b
  let M := fun t i j => cutForm (A.cuts t i) (P.boundary (atom (w j)))
  have diag (s : Finset I) : B (fun _ => ∑ j ∈ s, atom (w j)) =
      ∑ t, A.coeff t * ∏ i, ∑ j ∈ s, M t i j := by
    let x := ∑ j ∈ s, atom (w j)
    refine (sameBoundary kill (fun _ => x) (fun _ => L (bd P x))
      (fun _ => (hL x).symm)).trans ((hq _ (boundaryZone P x)).trans ((A.value _).trans ?_))
    apply sum_congr rfl
    intro t _
    apply congrArg (A.coeff t * ·)
    exact prod_congr rfl fun i _ => entrySum P (A.cuts t i) w s
  have hn : B (fun i => atom (w i)) ≠ 0 := (onAtoms (words ψ) w).trans_ne nz
  obtain ⟨t,_,σ,good⟩ := selectPermutation B (fun i => atom (w i))
    (eqs.symmetric (fun i => atom (w i))) A.coeff M diag hn
  refine ⟨⟨fun i => A.cuts t (σ.symm i), ?_, ?_⟩,fun i => free t (σ.symm i)⟩
  · intro i
    have a := (entry_ne_zero P (A.cuts t (σ.symm i)) (w (σ (σ.symm i)))).mp (good (σ.symm i))
    simpa only [Equiv.apply_symm_apply] using a
  · exact fun _ _ e hi hj => σ.symm.injective
      (A.apart t _ _ ⟨e,.inl ⟨rfl,rfl⟩⟩ _ _ hi hj)

end Kagome.Spin
