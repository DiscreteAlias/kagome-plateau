import Kagome.Span.Lines

/-! Divide by the coordinate factors on a minimal terminal support.
The two-point support needs homogeneity since its coordinates are opposite. -/

set_option autoImplicit false
namespace Kagome.Span
open Kagome.Disk Finset Polynomial
variable {V : Type*} {n : ℕ} {p : Func V}

noncomputable def project (i : V) (d : Vec V) : Vec V →ₗ[ℂ] Vec V where
  toFun z := z - z i • d
  map_add' z w := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c z := by simp [smul_sub, mul_smul]

/-- Algebraic division with remainder evaluated on the projection. -/
theorem splitAlong (hp : Hom n p) (i : V) (d : Vec V) :
    ∃ q, Hom (n-1) q ∧ ∀ z, p z = p (project i d z) + z i * q z := by
  induction hp with
  | zero _ => exact ⟨0, Hom.zero _, by simp⟩
  | const _ => exact ⟨0, Hom.zero _, by simp⟩
  | add _ _ a b =>
    obtain ⟨q,hq,e⟩ := a
    obtain ⟨r,hr,f⟩ := b
    refine ⟨_, hq.add hr, fun z => ?_⟩
    dsimp only
    rw [e z, f z]
    ring
  | @mul n p l hp ih =>
    have el (z : Vec V) : l (project i d z) = l z - z i * l d := by
      change l (z - z i • d) = _
      rw [map_sub, map_smul, smul_eq_mul]
    cases n with
    | zero =>
      refine ⟨_, hp.scale (l d), fun z => ?_⟩
      dsimp only
      rw [el, hp.dep_zero rfl (project i d z) z]
      ring
    | succ n =>
      obtain ⟨q,hq,eq⟩ := ih
      refine ⟨_, (hp.scale (l d)).add (Hom.mul (l.comp (project i d)) hq), fun z => ?_⟩
      simp only [LinearMap.comp_apply, el]
      rw [eq z]
      ring

theorem vanishAtZero (hp : Hom n p) (z d : Vec V)
    (hz : ∀ t : ℂ, t ≠ 0 → p (z + t • d) = 0) : p z = 0 := by
  letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨q,_,eq⟩ := hp.line z d
  have h : X * q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul, eval_X, eq, eval_zero]
    by_cases ht : t = 0
    · rw [ht, zero_mul]
    · simp only [hz t ht, mul_zero]
  have := (mul_eq_zero.mp h).resolve_left X_ne_zero
  simpa [this] using (eq 0).symm

variable [Fintype V] [DecidableEq V] {S T : Finset V}

def Vanishes (S T : Finset V) (p : Func V) : Prop :=
  ∀ i ∈ T, ∀ z, Zone S z → z i = 0 → p z = 0

omit [Fintype V] in
theorem otherPoint {i : V} (_hi : i ∈ S) (big : 2 ≤ S.card) :
    ∃ j ∈ S, i ≠ j := by
  by_contra! h
  have sub : S ⊆ {i} := fun j hj => mem_singleton.mpr (h j hj).symm
  have hc := card_le_card sub
  rw [card_singleton] at hc
  omega

theorem divideOne {i : V} (hp : Hom n p) (big : 2 ≤ S.card)
    (hi : i ∈ S) (van : ∀ z, Zone S z → z i = 0 → p z = 0) :
    ∃ q, Hom (n-1) q ∧ ∀ z, Zone S z → p z = z i * q z := by
  obtain ⟨j,hj,ne⟩ := otherPoint hi big
  obtain ⟨q,hq,eq⟩ := splitAlong hp i (diff j i)
  refine ⟨q,hq,fun z hz => ?_⟩
  have h : Zone S (project i (diff j i) z) := by
    simpa only [neg_smul, ← sub_eq_add_neg] using hz.shift (diff_zone hj hi) (-(z i))
  have atI : project i (diff j i) z i = 0 := by
    change (z - z i • diff j i) i = 0
    simp [diff, atom, ne]
  rw [eq z, van _ h atI, zero_add]

theorem keepVanishing {i : V} {q : Func V} (hsub : insert i T ⊆ S) (hi : i ∉ T)
    (short : S.card ≤ 2 → (insert i T).card ≤ n)
    (van : Vanishes S (insert i T) p)
    (hq : Hom (n-1) q) (eq : ∀ z, Zone S z → p z = z i * q z) :
    Vanishes S T q := by
  intro j hj z hz zj
  have iS := hsub (mem_insert_self i T)
  have jS := hsub (mem_insert_of_mem hj)
  have ij : i ≠ j := fun h => hi (h.symm ▸ hj)
  have aux (y : Vec V) (hy : Zone S y) (yj : y j = 0) (yi : y i ≠ 0) : q y = 0 := by
    have h := van j (mem_insert_of_mem hj) y hy yj
    rw [eq y hy] at h
    exact (mul_eq_zero.mp h).resolve_left yi
  by_cases zi : z i = 0
  · by_cases third : ∃ k ∈ S, k ≠ i ∧ k ≠ j
    · obtain ⟨k,hk,ki,kj⟩ := third
      refine vanishAtZero hq z (diff k i) ?_
      intro t ht
      exact aux _ (hz.shift (diff_zone hk iS) t)
        (by simp [diff, atom, zj, ij.symm, kj.symm])
        (by simp [diff, atom, zi, ki.symm, ht])
    · push Not at third
      have sub : S ⊆ {i,j} := by
        intro k hk
        simp only [mem_insert, mem_singleton]
        exact or_iff_not_imp_left.mpr (third k hk)
      have h2 : S.card ≤ 2 := (card_le_card sub).trans (by simp [ij])
      have he : z = 0 := by
        funext k
        by_cases ks : k ∈ S
        · have m := sub ks
          simp only [mem_insert, mem_singleton] at m
          rcases m with rfl | rfl <;> assumption
        · exact hz.2 _ ks
      have nn := short h2
      rw [card_insert_of_notMem hi] at nn
      have := card_pos.mpr (show T.Nonempty from ⟨j,hj⟩)
      rw [he]
      exact hq.at_zero (by omega)
  · exact aux z hz zj zi

/-- Peel every required coordinate. Nonvanishing forces enough degree. -/
theorem divideAll (hp : Hom n p) (big : 2 ≤ S.card) (sub : T ⊆ S)
    (short : S.card ≤ 2 → T.card ≤ n) (van : Vanishes S T p)
    (nz : ∃ z, Zone S z ∧ p z ≠ 0) :
    T.card ≤ n ∧ ∃ q, Hom (n-T.card) q ∧
      ∀ z, Zone S z → p z = (∏ i ∈ T, z i) * q z := by
  induction T using Finset.induction_on generalizing n p with
  | empty => exact ⟨by simp, p, by simpa, by simp⟩
  | insert i T hi ih =>
    obtain ⟨z,hz,hnz⟩ := nz
    have pos : 0 < n := by
      by_contra! h
      apply hnz
      rw [hp.dep_zero (by omega) z 0]
      exact van i (mem_insert_self _ _) _ (zone0 S) rfl
    have a := mem_insert_self i T
    obtain ⟨q,hq,eq⟩ := divideOne hp big (sub a) (van i a)
    have v := keepVanishing sub hi short van hq eq
    have nzq : q z ≠ 0 := fun h => hnz (by rw [eq z hz, h, mul_zero])
    have short' (h : S.card ≤ 2) : T.card ≤ n-1 := by
      have := short h
      rw [card_insert_of_notMem hi] at this
      omega
    obtain ⟨le,r,hr,er⟩ := ih hq (fun _ h => sub (mem_insert_of_mem h)) short' v ⟨z,hz,nzq⟩
    rw [card_insert_of_notMem hi]
    refine ⟨by omega, r, ?_, ?_⟩
    · rwa [show n - (T.card+1) = n-1-T.card by omega]
    · intro w hw
      rw [eq w hw, er w hw, prod_insert hi, mul_assoc]

end Kagome.Span
