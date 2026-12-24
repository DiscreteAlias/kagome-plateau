import Kagome.Certificate.Coverage
import Kagome.Certificate.ShapeCheck
import Kagome.Certificate.Result

/-! The coefficient table is a total indexing of the independent physical
five-subsets. Reading an absent word gives zero after the sector projection. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Local29
open Variational

def Valid (w : Word) : Prop :=
  w ⊆ patch29 ∧ w.card = 5 ∧ ∀ i ∈ w, ∀ j ∈ w, ¬ adjacent i j

theorem table_shape : testShape (positions.map row) witness 0 5 = true := by
  rw [row_order,shape]

theorem covered {w : Word} (sub : w ⊆ patch29) :
    present positions witness w = true ↔ Valid w := by
  have s : w ⊆ positions.toFinset := by rw [ordering.2]; exact sub
  rw [allowed_iff ordering.1 (by rw [ordering.2]) table_shape s]
  simp [Valid,eligible,sub]

theorem outside_table {w : Word} (h : ¬ Valid w) : coeff5 amplitudes w = 0 := by
  by_cases s : w ⊆ patch29
  · rw [amplitudes,layout.coeff s]
    exact omitted ((Bool.not_eq_true _).mp (mt (covered s).mp h))
  · simp [coeff5,s]

abbrev Allowed := {w : Word // Valid w}

theorem present_word (w : Allowed) : present positions witness w.val = true :=
  (covered w.property.1).mpr w.property

theorem in_order (w : Allowed) : w.val ⊆ positions.toFinset := by
  rw [ordering.2]
  exact w.property.1

noncomputable def rank (w : Allowed) : Fin 32425 :=
  ⟨indexOfWord positions witness w.val, countWords ▸ index_lt (present_word w)⟩

theorem rank_bijective : Function.Bijective rank := by
  constructor
  · intro u v e
    exact Subtype.ext (unique_index (in_order u) (in_order v)
      (present_word u) (present_word v) (congrArg Fin.val e))
  · intro i
    obtain ⟨w,s,h,e⟩ := exists_word ordering.1 table_shape i.val
      (by rw [countWords]; exact i.isLt)
    rw [ordering.2] at s
    exact ⟨⟨w,(covered s).mp h⟩,Fin.ext e⟩

noncomputable def numbering : Allowed ≃ Fin 32425 := Equiv.ofBijective rank rank_bijective

theorem lexicographic {u v : Allowed} (e : earlier positions u.val v.val) :
    numbering u < numbering v :=
  index_strict (present_word u) (present_word v) e

theorem table_length : (entries witness).length = 32425 :=
  (length_entries witness).trans countWords

theorem lookup (w : Allowed) :
    (entries witness)[(numbering w).val]? = some (coeff5 amplitudes w.val) := by
  rw [amplitudes,layout.coeff w.property.1]
  exact indexed (present_word w)

end Kagome.Local29
