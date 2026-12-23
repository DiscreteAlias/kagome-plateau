import Kagome.Span.Reduction

/-! General cut-product spanning by degree, terminal count, and the
number of terminal supports with a nonzero restriction. -/
set_option autoImplicit false
namespace Kagome.Span
open Kagome.Disk Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : Net V} {D S : Finset V}
  {n : ℕ} {p q : Func V}

noncomputable def active (D : Finset V) (p : Func V) : Finset (Finset V) := by
  classical
  exact D.powerset.filter (fun S => ∃ z, Zone S z ∧ p z ≠ 0)

omit [DecidableEq V] in
theorem active_iff : S ∈ active D p ↔ S ⊆ D ∧ ∃ z, Zone S z ∧ p z ≠ 0 := by
  classical
  simp only [active, mem_filter, mem_powerset]

theorem minimalSupport (hp : Hom n p) (hn : 2 ≤ n) (ha : (active D p).Nonempty) :
    ∃ S ∈ active D p, 2 ≤ S.card ∧ Vanishes S S p := by
  obtain ⟨T,hT,least⟩ := Finset.exists_min_image (active D p) Finset.card ha
  obtain ⟨sub,z,hz,ne⟩ := active_iff.mp hT
  refine ⟨T,hT,?_,?_⟩
  · by_contra! bad
    have zero : z = 0 := by
      by_cases ht : T.Nonempty
      · obtain ⟨u,hu⟩ := ht
        exact oneSiteZero (u := u) hz (fun v hv => card_le_one.mp (show T.card ≤ 1 by omega) v hv u hu)
      · funext v
        exact hz.2 _ (fun h => ht ⟨v,h⟩)
    exact ne (zero.symm ▸ hp.at_zero (by omega))
  · intro i hi y hy yi
    by_contra nz
    have lt := least (T.erase i)
      (active_iff.mpr ⟨(erase_subset _ _).trans sub,y,eraseZone hy yi,nz⟩)
    exact (card_erase_lt_of_mem hi).not_ge lt

/-- The lift uses all marked factors. It vanishes on every support
missing a mark, even those treated before the current restriction. -/
theorem fewerSupports (dis : Distinct G D) (hs : S ∈ active D p)
    (matchS : ∀ z, Zone S z → p z = (∏ i ∈ S, z i) * q z) :
    active D (fun z => p z - (marks G S).value z * q z) ⊂ active D p := by
  have sub := (active_iff.mp hs).1
  have lift (z : Vec V) (hz : Zone D z) :
      (marks G S).value z = ∏ i ∈ S, z i := marksValue dis sub hz
  constructor
  · intro T ht
    obtain ⟨td,z,hz,nz⟩ := active_iff.mp ht
    by_cases st : S ⊆ T
    · obtain ⟨y,hy,ny⟩ := (active_iff.mp hs).2
      exact active_iff.mpr ⟨td,y,hy.up st,ny⟩
    · obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp st
      refine active_iff.mpr ⟨td,z,hz,?_⟩
      have h0 := Finset.prod_eq_zero (f := z) hi (hz.2 i miss)
      simpa only [lift z (hz.up td), h0, zero_mul, sub_zero] using nz
  · intro h
    obtain ⟨_,z,hz,nz⟩ := active_iff.mp (h hs)
    exact nz (by simp only [lift z (hz.up sub), matchS z hz, sub_self])

/-- Every homogeneous polynomial function on the terminal zero-sum space
whose directional degrees respect every walk is a finite linear combination
of equally many cut factors, respecting every edge budget. -/
theorem spanning (sym : Sym G) (D : Finset V) (hp : Hom n p) (cap : Admits G D p) :
    Represents G D n p := by
  induction n using Nat.strong_induction_on generalizing G D p with
  | h n lower =>
    induction hd : D.card using Nat.strong_induction_on generalizing D p with
    | h d smaller =>
      by_cases dis : Distinct G D
      · by_cases hn : 2 ≤ n
        · induction heq : (active D p).card using Nat.strong_induction_on generalizing p with
          | h a earlier =>
            by_cases ha : (active D p).Nonempty
            · obtain ⟨S,hs,big,van⟩ := minimalSupport hp hn ha
              obtain ⟨sub,nz⟩ := active_iff.mp hs
              have ds : Distinct G S := fun i hi j hj => dis i (sub hi) j (sub hj)
              obtain ⟨enough,q,hq,eq⟩ := divideAll hp big (Subset.refl S) (by omega) van nz
              have pay : Spends G S q :=
                fun _ _ _ hi hj ne w => spendPair hp hq hi hj ne nz eq (cap.restrict sub hi hj w)
              obtain ⟨r,hr,er⟩ := lower (n - S.card) (by omega) (reducedSym sym S) S hq
                (reducedAdmits sym ds pay)
              have lift := liftBuilt sym ds pay hr
              rw [Nat.add_sub_of_le enough] at lift
              have agree (z : Vec V) (hz : Zone S z) : p z = (∏ i ∈ S, z i) * r z := by
                rw [eq z hz,er z hz]
              let f := fun z => p z - (marks G S).value z * r z
              have less : (active D f).card < a := by
                rw [← heq]
                exact card_lt_card (fewerSupports dis hs agree)
              have cf : Admits G D f := fun _ _ _ hi hj w z hz =>
                (cap hi hj w z hz).sub (lift.admits D hi hj w z hz)
              obtain ⟨t,ht,et⟩ := earlier _ less (hp.sub lift.hom) cf rfl
              refine ⟨_,ht.add lift, fun z hz => ?_⟩
              have ee := et z hz
              change p z - (marks G S).value z * r z = t z at ee
              exact (sub_eq_iff_eq_add.mp ee)
            · refine ⟨0,Built.zero,fun z hz => ?_⟩
              by_contra nz
              exact ha ⟨D,active_iff.mpr ⟨Subset.refl _,z,hz,nz⟩⟩
        · have cases : n = 0 ∨ n = 1 := by omega
          rcases cases with rfl | rfl
          · exact constantCase G D hp
          · exact linearCase sym dis hp
      · unfold Distinct at dis
        push Not at dis
        obtain ⟨u,hu,v,hv,w,ne⟩ := dis
        have lt : (D.erase u).card < d := hd ▸ card_erase_lt_of_mem hu
        exact merge cap hu hv ne w (smaller _ lt _ hp (cap.restrict (erase_subset _ _)) rfl)

end Kagome.Span
