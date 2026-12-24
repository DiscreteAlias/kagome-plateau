import Kagome.Heisenberg.Chunks
import Kagome.Heisenberg.Exact
import Kagome.Certificate.Coverage

/-! Lexicographic indexing of the *full* five-spin sector. At a given
site, the occupied branch precedes the unoccupied branch. The zero
amplitudes of this witness have indices in precisely the same way. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 4000000
namespace Kagome.Isotropic
open Kagome.Local29 Kagome.Variational Finset

theorem membership {xs : List Site} {t : Tree} {w : Word} {k : ℕ}
    (nd : xs.Nodup) (ok : scan t xs.length k = true) (s : w ⊆ xs.toFinset) :
    present xs t w = true ↔ k + w.card = 5 := by
  induction xs generalizing t w k with
  | nil =>
    have z : w = ∅ := by simpa using s
    subst w
    cases t <;> simp [scan,present] at ok ⊢ <;> omega
  | cons x xs ih =>
    have size := card_le_card s
    rw [List.toFinset_card_of_nodup nd,List.length_cons] at size
    cases t with
    | absent =>
      simp [scan] at ok
      rw [no_entry]
      simp only [Bool.false_eq_true, false_iff]
      omega
    | value _ => simp [scan] at ok
    | fork l r =>
      simp only [scan,List.length_cons,Bool.and_eq_true,Nat.add_sub_cancel] at ok
      rw [List.toFinset_cons] at s
      obtain ⟨d,nd'⟩ := List.nodup_cons.mp nd
      by_cases m : x ∈ w
      · have sub : w.erase x ⊆ xs.toFinset := by
          intro y h
          exact (mem_insert.mp (s (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
        have e := (skip_insert d r (w.erase x)).1
        rw [insert_erase m] at e
        rw [present,decide_eq_true m]
        change present xs r w = true ↔ _
        rw [e,ih nd' ok.2 sub]
        have := card_erase_add_one m
        omega
      · have sub : w ⊆ xs.toFinset := by
          intro y h
          exact (mem_insert.mp (s h)).resolve_left (fun e => m (e ▸ h))
        rw [present,decide_eq_false m]
        exact ih nd' ok.1.2 sub

theorem layout : Layout positions stateTree :=
  ⟨ordering.1,ordering.2,scan_weight chunk.valid⟩

theorem bounded : Bounded stateTree := scan_bound chunk.valid

noncomputable def amplitudes : Coeff := read positions stateTree

abbrev SectorWord := {w : Word // w ∈ patch29.powersetCard 5}

theorem covered {w : Word} (s : w ⊆ patch29) :
    present positions stateTree w = true ↔ w.card = 5 := by
  rw [← ordering.2] at s
  simpa using membership ordering.1 (t:=stateTree) (k:=0) chunk.valid s

theorem present_word (w : SectorWord) : present positions stateTree w.val = true :=
  (covered (mem_powersetCard.mp w.property).1).mpr (mem_powersetCard.mp w.property).2

theorem subset_positions (w : SectorWord) : w.val ⊆ positions.toFinset := by
  rw [ordering.2]
  exact (mem_powersetCard.mp w.property).1

noncomputable def rank (w : SectorWord) : Fin 118755 :=
  ⟨indexOfWord positions stateTree w.val,by rw [← chunk.count]; exact index_lt (present_word w)⟩

theorem sector_card : Fintype.card SectorWord = 118755 := by
  unfold SectorWord
  rw [Fintype.card_coe,card_powersetCard,chart_counts.1]
  decide +kernel

theorem rank_bijective : Function.Bijective rank := by
  rw [Fintype.bijective_iff_injective_and_card,sector_card,Fintype.card_fin]
  refine ⟨?_,rfl⟩
  intro u v e
  exact Subtype.ext (unique_index (subset_positions u) (subset_positions v)
    (present_word u) (present_word v) (congrArg Fin.val e))

noncomputable def numbering : SectorWord ≃ Fin 118755 := Equiv.ofBijective rank rank_bijective

theorem lexicographic {u v : SectorWord} (e : earlier positions u.val v.val) :
    numbering u < numbering v :=
  index_strict (present_word u) (present_word v) e

theorem table_length : (entries stateTree).length = 118755 :=
  (length_entries stateTree).trans chunk.count

theorem lookup (w : SectorWord) :
    (entries stateTree)[(numbering w).val]? = some (coeff5 amplitudes w.val) := by
  rw [amplitudes,layout.coeff (mem_powersetCard.mp w.property).1]
  exact indexed (present_word w)

theorem norm : intD amplitudes = 24209798462 := by
  have e : positions.map (mode ∅ ∅) = List.replicate 29 Gate.free := by decide +kernel
  rw [amplitudes,layout.norm,e]
  exact signed bounded (xs:=List.replicate 29 Gate.free) chunk.norm
    24209798462 (by decide) (by decide) (by decide)

end Kagome.Isotropic
