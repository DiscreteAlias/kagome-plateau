import Kagome.Certificate.Codes

/-! A sequence of proved small integer equalities is added in exactly
the order of the physical bonds. The index of the inductive proposition
prevents a skipped, duplicated, or misassigned row. -/
set_option autoImplicit false
namespace Kagome.Local29
open Variational

inductive Batch (t : Tree) : List Code → ℤ → ℤ → Prop
  | nil : Batch t [] 0 0
  | outer {rest a b} : Batch t rest a b → Batch t (none :: rest) a b
  | active {h p rest x y a b} :
      score h t = x → score p t = y → Batch t rest a b →
        Batch t (some (h,p) :: rest) (x+a) (y+b)

theorem Batch.sum {t : Tree} {l : List Code} {a b : ℤ} (h : Batch t l a b) :
    (l.map (fun o => (joint t o).1)).sum = a ∧
    (l.map (fun o => (joint t o).2)).sum = b := by
  induction h with
  | nil => simp
  | outer _ ih => simp only [List.map_cons,List.sum_cons,ih.1,ih.2]; simp [joint]
  | active x y _ ih => simp only [List.map_cons,List.sum_cons,ih.1,ih.2]; simp [joint,x,y]

theorem Batch.physical {t : Tree} {a b : ℤ} (h : Batch t codes a b)
    (ok : Layout positions t) :
    intT (read positions t) = a ∧ intP (read positions t) = b := by
  rw [intT,intP,expand_faces,expand_faces]
  have s := h.sum
  rw [← geometry] at s
  simpa only [List.map_map,Function.comp_def,joint_correct ok] using s

end Kagome.Local29
