import Kagome.Certificate.Shape
import Kagome.Certificate.Index

/-! Splitting the coverage check near the root bounds peak kernel memory. -/
set_option autoImplicit false
namespace Kagome.Local29

theorem branch (t : Tree) (i a : ℕ) (xs : List (ℕ × ℕ)) (m k : ℕ) :
    testShape ((i,a)::xs) t m k = true ↔
      ((!tip t) = true ∧ testShape xs (child false t) m k = true) ∧
      (if k == 0 || m.testBit i then emptyNode (child true t)
       else testShape xs (child true t) (m ||| a) (k-1)) = true := by
  cases t <;> simp only [testShape,child,Bool.and_eq_true]
  rfl

theorem allow (t : Tree) (i a : ℕ) (xs : List (ℕ × ℕ)) (m k : ℕ)
    (h : (tip t || k == 0 || m.testBit i) = false)
    (l : testShape xs (child false t) m k = true)
    (r : testShape xs (child true t) (m ||| a) (k-1) = true) :
    testShape ((i,a)::xs) t m k = true := by
  simp only [Bool.or_eq_false_iff] at h
  exact (branch ..).mpr ⟨⟨by simp [h],l⟩,by simp [h,r]⟩

theorem block_high (t : Tree) (i a : ℕ) (xs : List (ℕ × ℕ)) (m k : ℕ)
    (h : (!tip t && m.testBit i && emptyNode (child true t)) = true)
    (l : testShape xs (child false t) m k = true) :
    testShape ((i,a)::xs) t m k = true := by
  simp only [Bool.and_eq_true] at h
  exact (branch ..).mpr ⟨⟨h.1.1,l⟩,by simp [h.1.2,h.2]⟩

end Kagome.Local29
