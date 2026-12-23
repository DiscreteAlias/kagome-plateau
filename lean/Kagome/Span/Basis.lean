import Kagome.Span.Polynomial

/-! The space is defined independently of cuts. Its elements are functions
on the terminal hyperplane, so independence is tested after restriction. -/
set_option autoImplicit false
namespace Kagome.Span
open Finset Kagome.Disk

variable {V : Type} [Fintype V] [DecidableEq V] {p : Func V} {n : ℕ}

theorem toMv (h : Hom n p) :
    ∃ P : MvPolynomial V ℂ, P.IsHomogeneous n ∧ ∀ z, MvPolynomial.eval z P = p z := by
  induction h with
  | zero n => exact ⟨0,MvPolynomial.isHomogeneous_zero V ℂ n,by simp⟩
  | const c => exact ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C V c,by simp⟩
  | add _ _ i j =>
    obtain ⟨P,hP,eP⟩ := i
    obtain ⟨Q,hQ,eQ⟩ := j
    exact ⟨P+Q,hP.add hQ,by simp [eP,eQ]⟩
  | mul l _ ih =>
    obtain ⟨P,hP,eP⟩ := ih
    let L : MvPolynomial V ℂ := ∑ i, MvPolynomial.C (l (atom i)) * MvPolynomial.X i
    have lin : L.IsHomogeneous 1 := by
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      exact (MvPolynomial.isHomogeneous_C V (l (atom i))).mul (MvPolynomial.isHomogeneous_X ℂ i)
    have eval (z : Vec V) : MvPolynomial.eval z L = l z := by
      calc
        _ = l (∑ i, z i • atom i) := by simp [L,map_sum,mul_comm]
        _ = _ := by rw [basisSum]
    exact ⟨P*L,hP.mul lin,by simp [eP,eval,mul_comm]⟩

abbrev Domain (D : Finset V) := {z : Vec V // Zone D z}

/-- Polynomials restricted to the terminal zero-sum space with all walk bounds. -/
def allowed (G : Net V) (D : Finset V) (n : ℕ) : Submodule ℂ (Domain D → ℂ) where
  carrier := {f | ∃ p : Func V, Hom n p ∧ Admits G D p ∧ ∀ z : Domain D, p z.val = f z}
  zero_mem' := ⟨0,Hom.zero _,fun _ _ _ _ _ _ _ _ => lineConst _ 0,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨p,hp,ap,ep⟩ ⟨q,hq,aq,eq⟩
    exact ⟨_,hp.add hq,fun _ _ _ u v w z h => (ap u v w z h).add (aq u v w z h),
      fun z => congrArg₂ (· + ·) (ep z) (eq z)⟩
  smul_mem' := by
    rintro c f ⟨p,hp,ap,ep⟩
    refine ⟨_,hp.scale c,?_,fun z => congrArg (c * ·) (ep z)⟩
    intro u v k a b w z h
    simpa only [Nat.zero_add] using (lineConst 0 c).mul (ap a b w z h)

variable {r : V → V → Prop} {D : Finset V}

local instance : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective

theorem allowed_iff (conn : Connected r) (f : Domain D → ℂ) :
    f ∈ allowed (unitNet r) D n ↔ ∃ P : MvPolynomial V ℂ, P.IsHomogeneous n ∧
      (∀ u ∈ D, ∀ v ∈ D, ∀ z, Zone D z →
        (onLine P z (diff u v)).natDegree ≤ distance conn u v) ∧
      ∀ z : Domain D, MvPolynomial.eval z.val P = f z := by
  constructor
  · rintro ⟨p,hp,ap,ep⟩
    obtain ⟨P,hP,eP⟩ := toMv hp
    refine ⟨P,hP,?_,fun z => (eP _).trans (ep z)⟩
    intro u a v b z h
    obtain ⟨q,hq,eq⟩ := (shortest conn).mp ap u a v b z h
    have same : onLine P z (diff u v) = q :=
      Polynomial.funext fun t => (evalLine P z (diff u v) t).trans ((eP _).trans (eq t).symm)
    rwa [same]
  · rintro ⟨P,hP,ap,ep⟩
    exact ⟨_,fromMv hP, (shortest conn).mpr fun u a v b z h =>
      ⟨_,ap u a v b z h,evalLine P z (diff u v)⟩,ep⟩

abbrev Choices (r : V → V → Prop) (n : ℕ) :=
  {A : Fin n → V → Bool // DisjointCuts r A}

noncomputable def generator (D : Finset V) (A : Choices r n) :
    allowed (unitNet r) D n := by
  let b : Block V := ⟨Fin n, inferInstance, A.val⟩
  have size : b.size = n := Fintype.card_fin _
  exact ⟨fun z => b.value z.val, b.value, size ▸ blockHom b,
    blockAdmits (b := b) (fits_iff.mpr A.property) D, fun _ => rfl⟩

theorem generates (sym : ∀ x y, r x y → r y x) (D : Finset V) (n : ℕ) :
    ⊤ ≤ Submodule.span ℂ (Set.range (generator (r := r) (n := n) D)) := by
  intro f _
  obtain ⟨p,hp,ap,ep⟩ := f.property
  have netSym : Sym (unitNet r) := fun x y _ h => ⟨sym x y h.1,h.2⟩
  obtain ⟨q,b,eq⟩ := spanning netSym D hp ap
  obtain ⟨a⟩ := explicitSum (I := Fin n) (r := r) (q := q) (by simpa using b)
  let gen (j : a.terms) := generator D (r := r) ⟨a.cuts j,a.apart j⟩
  have repr : f = ∑ j, a.coeff j • gen j := by
    apply Subtype.ext
    funext z
    rw [Submodule.coe_sum,Finset.sum_apply,← ep z,eq _ z.property,a.value]
    rfl
  rw [repr]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a.cuts j,a.apart j⟩,rfl⟩)

/-- A single finite basis works for the whole space, for each fixed r,D,n.
The members are products as functions on the terminal hyperplane. -/
theorem cutBasis (sym : ∀ x y, r x y → r y x) (D : Finset V) (n : ℕ) :
    ∃ J : Type, Finite J ∧ ∃ b : Module.Basis J ℂ (allowed (unitNet r) D n),
      ∀ j, ∃ A : Fin n → V → Bool, DisjointCuts r A ∧
        ∀ z : Domain D, (b j).val z = ∏ i, cutForm (A i) z.val := by
  classical
  obtain ⟨J,a,inj,sp,li⟩ :=
    exists_linearIndependent' ℂ (generator (r := r) (n := n) D)
  have s := (generates sym D n).trans (le_of_eq sp.symm)
  refine ⟨J,Finite.of_injective a inj,Module.Basis.mk li s,?_⟩
  intro j
  refine ⟨(a j).val,(a j).property,?_⟩
  intro z
  rw [Module.Basis.mk_apply]
  rfl

end Kagome.Span
