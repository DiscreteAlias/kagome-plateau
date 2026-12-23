import Kagome.Spin.Sites
import Kagome.Span.Coefficients

/-! Recover sector amplitudes from indexed words. A coefficient with a
repeated spin is zero. Valid orderings of the same occupied set give
exactly the same amplitude, with no factorial factor. -/
set_option autoImplicit false
namespace Kagome.Spin
open Finset Function Kagome.Disk Kagome.Span

variable {E I V F : Type} [DecidableEq E] [Fintype I]

def occ (w : I → E) : Finset E := univ.image w

def Sector (k : ℕ) (ψ : State E) : Prop := ∀ s, s.card ≠ k → ψ s = 0

noncomputable def project (k : ℕ) : Op E where
  toFun ψ s := if s.card = k then ψ s else 0
  map_add' ψ φ := by funext s; by_cases h : s.card = k <;> simp [h]
  map_smul' c ψ := by funext s; by_cases h : s.card = k <;> simp [h]

omit [DecidableEq E] in
theorem project_apply (k : ℕ) (ψ : State E) (s : Finset E) :
    project k ψ s = if s.card = k then ψ s else 0 := rfl

omit [DecidableEq E] in
theorem project_sector (k : ℕ) (ψ : State E) : Sector k (project k ψ) := by
  intro s ne
  simp [project_apply,ne]

omit [DecidableEq E] in
theorem sector_iff (k : ℕ) (ψ : State E) : Sector k ψ ↔ project k ψ = ψ := by
  constructor
  · intro h
    funext s
    by_cases hs : s.card = k
    · simp [project_apply,hs]
    · simp [project_apply,hs,h s hs]
  · intro h
    exact h ▸ project_sector k ψ

noncomputable def words (ψ : State E) (w : I → E) : ℂ :=
  if (occ w).card = Fintype.card I then ψ (occ w) else 0

theorem full_iff (w : I → E) : (occ w).card = Fintype.card I ↔ Injective w := by
  constructor
  · intro h
    have inj := Finset.card_image_iff.mp (show (univ.image w).card = univ.card by
      rw [card_univ]; exact h)
    exact fun _ _ e => inj (mem_univ _) (mem_univ _) e
  · intro h
    rw [occ,card_image_of_injective _ h,card_univ]

theorem distinct_word (ψ : State E) {w : I → E} (h : Injective w) :
    words ψ w = ψ (occ w) := if_pos ((full_iff w).mpr h)

theorem repeated_word (ψ : State E) (w : I → E) (i j : I) (ne : i ≠ j) (e : w i = w j) :
    words ψ w = 0 := if_neg (fun h => ne ((full_iff w).mp h e))

theorem perm_word (ψ : State E) (w : I → E) (σ : Equiv.Perm I) :
    words ψ (w ∘ σ) = words ψ w := by
  have eq : occ (w ∘ σ) = occ w := by
    classical
    rw [occ,occ,← image_image, image_univ_of_surjective σ.surjective]
  rw [words,words,eq]

theorem list_set (s : Finset E) (card : s.card = Fintype.card I) :
    ∃ w : I → E, occ w = s := by
  let e : I ≃ ↥s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,card])
  refine ⟨fun i => (e i).val, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (e i).property
  · intro hx
    exact mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,by simp⟩

theorem reordering {u v : I → E} (h : occ u = occ v) (full : (occ u).card = Fintype.card I) :
    ∃ σ : Equiv.Perm I, u = v ∘ σ := by
  have hit (i : I) : ∃ j, v j = u i := by
    have a : u i ∈ occ u := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨j,_,e⟩ := mem_image.mp (h ▸ a : u i ∈ occ v)
    exact ⟨j,e⟩
  choose t ht using hit
  have inj : Injective t := fun i j eq =>
    (full_iff u).mp full ((ht i).symm.trans ((congrArg v eq).trans (ht j)))
  exact ⟨Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card t).mpr ⟨inj,rfl⟩),
    funext (fun i => (ht i).symm)⟩

noncomputable def restore (a : (I → E) → ℂ) (s : Finset E) : ℂ :=
  if h : s.card = Fintype.card I then a (Classical.choose (list_set s h)) else 0

theorem restore_sector (a : (I → E) → ℂ) : Sector (Fintype.card I) (restore a) :=
  fun _ ne => dif_neg ne

theorem restore_words (ψ : State E) :
    restore (words ψ : (I → E) → ℂ) = project (Fintype.card I) ψ := by
  funext s
  rw [restore,project_apply]
  by_cases h : s.card = Fintype.card I
  · rw [dif_pos h,words, Classical.choose_spec (list_set s h)]
  · rw [dif_neg h,if_neg h]

theorem words_restore {a : (I → E) → ℂ}
    (sym : ∀ w (σ : Equiv.Perm I), a (w ∘ σ) = a w)
    (rep : ∀ w i j, i ≠ j → w i = w j → a w = 0) :
    words (restore a) = a := by
  funext w
  by_cases h : (occ w).card = Fintype.card I
  · rw [words,if_pos h,restore,dif_pos h]
    have e := Classical.choose_spec (list_set (occ w) h)
    obtain ⟨σ,hs⟩ := reordering e (e.symm ▸ h)
    rw [hs,sym]
  · obtain ⟨i,j,eq,ne⟩ := not_injective_iff.mp (mt (full_iff w).mpr h)
    rw [words, if_neg h,rep w i j ne eq]

/-- Index a measured set by its own elements, with no arbitrary ordering. -/
def listed (s : Finset E) (i : ↥s) : E := i.val

theorem occ_listed (s : Finset E) : occ (listed s) = s := by
  ext e
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact i.property
  · exact fun h => mem_image.mpr ⟨⟨e,h⟩,mem_univ _,rfl⟩

theorem listed_value (ψ : State E) (s : Finset E) : words ψ (listed s) = ψ s := by
  rw [words,occ_listed,Fintype.card_coe,if_pos rfl]

end Kagome.Spin
