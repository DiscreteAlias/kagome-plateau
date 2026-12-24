import Kagome.Variational.Frozen

/-! A tensor product in the full subset basis, with each input extended by
the all-up state off its own support. No tensor factorization of a matrix
element is postulated. -/
set_option autoImplicit false
namespace Kagome.Variational
open Spin Finset
open scoped ComplexConjugate

variable {E : Type} [DecidableEq E] {S T : Finset E} {ψ φ : State E}

/-- Amplitudes vanish if even one down spin is outside S. -/
def On (S : Finset E) (ψ : State E) : Prop := ∀ w, ψ w ≠ 0 → w ⊆ S

omit [DecidableEq E] in
theorem On.frozen (a : On S ψ) {i : E} (out : i ∉ S) : Frozen i ψ := by
  intro w mem
  by_contra h
  exact out (a w h mem)

theorem On.raise (a : On S ψ) (i : E) : On S (Spin.raise i ψ) := by
  intro w h
  rw [raise_apply] at h
  split at h
  · exact False.elim (h rfl)
  · exact (subset_insert i w).trans (a _ h)

theorem On.number (a : On S ψ) (i : E) : On S (Spin.number i ψ) := by
  intro w h
  rw [number_apply] at h
  split at h
  · exact a _ h
  · exact False.elim (h rfl)

noncomputable def join (S : Finset E) (ψ φ : State E) : State E :=
  fun w => ψ (w ∩ S) * φ (w \ S)

theorem join_on (a : On S ψ) (b : On T φ) : On (S ∪ T) (join S ψ φ) := by
  intro w h i hi
  have hl := a (w ∩ S) (left_ne_zero_of_mul h)
  have hr := b (w \ S) (right_ne_zero_of_mul h)
  by_cases m : i ∈ S
  · exact mem_union_left _ (hl (mem_inter.mpr ⟨hi,m⟩))
  · exact mem_union_right _ (hr (mem_sdiff.mpr ⟨hi,m⟩))

theorem join_sector {k l : ℕ} (a : Sector k ψ) (b : Sector l φ) (S : Finset E) :
    Sector (k+l) (join S ψ φ) := by
  intro w h
  unfold join
  by_cases m : (w ∩ S).card = k
  · have n : (w \ S).card ≠ l := by
      intro he
      exact h ((card_inter_add_card_sdiff w S).symm.trans (congrArg₂ Nat.add m he))
    rw [b _ n,mul_zero]
  · rw [a _ m,zero_mul]

theorem join_comm (d : Disjoint S T) (a : On S ψ) (b : On T φ) :
    join S ψ φ = join T φ ψ := by
  funext w
  by_cases sub : w ⊆ S ∪ T
  · have ht : w \ S = w ∩ T := by
      ext i
      simp only [mem_inter,mem_sdiff]
      have e : i ∈ w → i ∈ S ∨ i ∈ T := fun h => mem_union.mp (sub h)
      have f : i ∈ S → i ∉ T := fun h => disjoint_left.mp d h
      tauto
    have hs : w \ T = w ∩ S := by
      ext i
      simp only [mem_inter,mem_sdiff]
      have e : i ∈ w → i ∈ S ∨ i ∈ T := fun h => mem_union.mp (sub h)
      have f : i ∈ S → i ∉ T := fun h => disjoint_left.mp d h
      tauto
    rw [join,join,ht,hs,mul_comm]
  · have l : join S ψ φ w = 0 := by_contra fun h => sub (join_on a b w h)
    have r : join T φ ψ w = 0 := by_contra fun h => sub (by
      rw [union_comm]; exact join_on b a w h)
    rw [l,r]

theorem join_raise {i : E} (m : i ∈ S) (ψ φ : State E) :
    raise i (join S ψ φ) = join S (raise i ψ) φ := by
  funext w
  have l : insert i w ∩ S = insert i (w ∩ S) := by ext; simp; grind
  have r : insert i w \ S = w \ S := by ext; simp; grind
  by_cases h : i ∈ w <;> simp [join, raise_apply, h, m, l, r]

theorem join_number {i : E} (m : i ∈ S) (ψ φ : State E) :
    number i (join S ψ φ) = join S (number i ψ) φ := by
  funext w
  by_cases h : i ∈ w <;> simp [join, number_apply,h,m]

variable [Fintype E]

omit [DecidableEq E] in
theorem bra_on (a : On S ψ) (φ : State E) :
    bra ψ φ = ∑ w ∈ S.powerset, conj (ψ w) * φ w := by
  symm
  apply sum_subset (subset_univ _)
  intro w _ out
  have h : ψ w = 0 := by_contra fun ne => out (mem_powerset.mpr (a w ne))
  simp [h]

theorem bra_join (d : Disjoint S T) (a : On S ψ) (b : On T φ) (x y : State E) :
    bra (join S ψ φ) (join S x y) = bra ψ x * bra φ y := by
  rw [bra_on (join_on a b),bra_on a,bra_on b,sum_mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun w _ => (w ∩ S,w \ S)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro w h
    refine mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr ?_⟩
    intro i hi
    obtain ⟨im,ino⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (mem_powerset.mp h im)).resolve_left ino
  · intro p h
    have e := mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp e.1) (mem_powerset.mp e.2))
  · intro w _
    ext; simp; tauto
  · rintro ⟨l,r⟩ h
    obtain ⟨lh,rh⟩ := mem_product.mp h
    have ll : l ⊆ S := mem_powerset.mp lh
    have rr : r ⊆ T := mem_powerset.mp rh
    apply Prod.ext
    · change (l ∪ r) ∩ S = l
      ext i
      simp only [mem_inter,mem_union]
      have u : i ∈ l → i ∈ S := fun hi => ll hi
      have v : i ∈ r → i ∉ S := fun hi hs => disjoint_left.mp d hs (rr hi)
      tauto
    · change (l ∪ r) \ S = r
      ext i
      simp only [mem_sdiff,mem_union]
      have u : i ∈ l → i ∈ S := fun hi => ll hi
      have v : i ∈ r → i ∉ S := fun hi hs => disjoint_left.mp d hs (rr hi)
      tauto
  · intro w _
    simp only [join,map_mul]
    ring

theorem mass_join (d : Disjoint S T) (a : On S ψ) (b : On T φ) :
    mass (join S ψ φ) = mass ψ * mass φ := by
  have h := bra_join d a b ψ φ
  rw [bra_self,bra_self,bra_self,← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

end Kagome.Variational
