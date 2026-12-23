import Kagome.Spin.Kernel
import Kagome.Spin.Words

/-! A triangle row tests the three possible insertions at one slot.
Collisions with a retained spin and repetitions among retained spins
are treated separately. Empty sectors require no predecessor sector. -/
set_option autoImplicit false
namespace Kagome.Spin
open Finset Function Kagome.Disk Kagome.Span

variable {E V F I : Type} [DecidableEq E] [Fintype I] [DecidableEq I]

def rest (w : I → E) (i : I) : Finset E := (univ.erase i).image w

theorem rest_size (w : I → E) (i : I) : (rest w i).card < Fintype.card I := by
  have lt := Finset.card_erase_lt_of_mem (mem_univ i)
  rw [card_univ] at lt
  exact lt_of_le_of_lt card_image_le lt

theorem update_set (w : I → E) (i : I) (e : E) : occ (update w i e) = insert e (rest w i) := by
  have keep : (univ.erase i).image (update w i e) = rest w i :=
    image_congr (fun _ h => update_of_ne (mem_erase.mp h).1 _ _)
  have h := image_insert (update w i e) i (univ.erase i)
  rw [insert_erase (mem_univ i),update_self,keep] at h
  exact h

theorem row_term (ψ : State E) (w : I → E) (i : I) (e : E) :
    words ψ (update w i e) =
      if (rest w i).card + 1 = Fintype.card I then raise e ψ (rest w i) else 0 := by
  rw [words,update_set,raise_apply]
  by_cases h : e ∈ rest w i
  · rw [insert_eq_of_mem h,if_neg (rest_size w i).ne,if_pos h,ite_self]
  · rw [card_insert_of_notMem h, if_neg h]

theorem to_coeff {P : Patch V E F} {ψ : State E} (h : Cancels P ψ) :
    CoeffEq P (words ψ : (I → E) → ℂ) := by
  refine ⟨perm_word ψ,repeated_word ψ,?_⟩
  intro w i f
  simp only [row_term]
  split
  · exact congrFun (h f) (rest w i)
  · simp

theorem make_rest (s : Finset E) (hs : s.card + 1 = Fintype.card I) (d : E) :
    ∃ (w : I → E) (i : I), rest w i = s := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  let u := (univ : Finset I).erase i
  let e : ↥u ≃ ↥s := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe]
    unfold u
    rw [card_erase_of_mem (mem_univ i),card_univ]
    omega)
  let w (j : I) := if h : j ∈ u then (e ⟨j,h⟩).val else d
  refine ⟨w,i,?_⟩
  change u.image w = s
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [show w j = _ from dif_pos hj]
    exact (e ⟨j,hj⟩).property
  · intro hx
    let j := e.symm ⟨x,hx⟩
    refine mem_image.mpr ⟨j.val,j.property,?_⟩
    simp only [w,dif_pos j.property,Subtype.coe_eta]
    simp [j]

omit [Fintype I] [DecidableEq I] in
theorem raise_off_sector {k : ℕ} {ψ : State E} (sec : Sector k ψ)
    (s : Finset E) (ne : s.card + 1 ≠ k) (e : E) : raise e ψ s = 0 := by
  rw [raise_apply]
  split
  · rfl
  · rename_i off
    exact sec _ (by rwa [card_insert_of_notMem off])

theorem from_coeff {P : Patch V E F} {ψ : State E} (sec : Sector (Fintype.card I) ψ)
    (h : CoeffEq P (words ψ : (I → E) → ℂ)) : Cancels P ψ := by
  intro f
  funext s
  by_cases hs : s.card + 1 = Fintype.card I
  · obtain ⟨w,i,rfl⟩ := make_rest s hs (P.a f)
    have eq := h.cancel w i f
    simp only [row_term,if_pos hs] at eq
    exact eq
  · simp only [Q,LinearMap.add_apply,Pi.add_apply,raise_off_sector sec s hs,add_zero,Pi.zero_apply]

theorem restore_cancels {P : Patch V E F} {a : (I → E) → ℂ} (h : CoeffEq P a) :
    Cancels P (restore a) := by
  apply from_coeff (restore_sector a)
  rw [words_restore h.symmetric h.repeated]
  exact h

variable [Fintype E] [Fintype F]

theorem kernel_coeff (P : Patch V E F) {ψ : State E} (sec : Sector (Fintype.card I) ψ) :
    K P ψ = 0 ↔ CoeffEq P (words ψ : (I → E) → ℂ) := by
  rw [kernel_iff]
  exact ⟨to_coeff,from_coeff sec⟩

theorem kernel_project (P : Patch V E F) {ψ : State E} (h : K P ψ = 0) (k : ℕ) :
    K P (project k ψ) = 0 := by
  have hh := restore_cancels (to_coeff (I := Fin k) ((kernel_iff P ψ).mp h))
  rw [restore_words,Fintype.card_fin] at hh
  exact cancels_kernel hh

end Kagome.Spin
