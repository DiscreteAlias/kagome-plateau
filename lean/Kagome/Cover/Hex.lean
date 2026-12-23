import Kagome.Cover.Directions

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

variable {T : Type} [AddCommGroup T] {u v : T}

theorem hex_sides (x : T) (a b c : Dir) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (i : Site T) :
    Touch u v i x ↔
      i = spinAt (x-shift u v b) a ∨ i = spinAt (x-shift u v a) b ∨
      i = spinAt (x-shift u v a) c ∨ i = spinAt (x-shift u v c) a ∨
      i = spinAt (x-shift u v c) b ∨ i = spinAt (x-shift u v b) c := by
  classical
  rw [← mem_star,starAt]
  rcases parts a with rfl|rfl|rfl <;> rcases parts b with rfl|rfl|rfl <;>
    rcases parts c with rfl|rfl|rfl <;>
    first | contradiction | (simp [spinAt,shift]; tauto)

variable {a b c d e f : Site T} (sys : SystoleAtLeast u v 4)

theorem delta (h : down u v a = down u v b) :
    shift u v (dir a) - shift u v (dir b) = up a - up b := by
  rw [down_eq,down_eq] at h
  rw [sub_eq_sub_iff_add_eq_add]
  rw [sub_eq_sub_iff_add_eq_add] at h
  exact (by rw [add_comm, h.symm])

include sys in
theorem four_open (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d)
    (h : down u v a = down u v b) (j : up b = up c) (k : down u v c = down u v d) :
    up a ≠ up d := by
  intro eq
  have zero : shift u v (dir a) + shift u v (dir c) + shift u v 2 =
      shift u v (dir b) + shift u v (dir d) + shift u v 2 := by
    apply add_right_cancel_iff.mpr
    rw [← sub_eq_zero]
    rw [show ∀ i j k l : T, i+j-(k+l) = i-k+(j-l) by intros; abel]
    rw [delta h,delta k,j,eq]
    abel
  obtain ⟨x,y⟩ := same_sums sys _ _ _ _ _ _ zero
  exact no_four _ _ _ _ (down_ne ab h) (up_ne bc j) (down_ne cd k)
    (add_right_cancel x) (add_right_cancel y)

include sys in
theorem six_closed (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (de : d ≠ e) (ef : e ≠ f)
    (h : down u v a = down u v b) (j : up b = up c) (k : down u v c = down u v d)
    (m : up d = up e) (n : down u v e = down u v f) (q : up f = up a) :
    ∃ z, ∀ i, Touch u v i z ↔ i=a ∨ i=b ∨ i=c ∨ i=d ∨ i=e ∨ i=f := by
  have zero : shift u v (dir a) + shift u v (dir c) + shift u v (dir e) =
      shift u v (dir b) + shift u v (dir d) + shift u v (dir f) := by
    rw [← sub_eq_zero]
    rw [show ∀ i j k l m n : T, i+j+k-(l+m+n) = i-l+(j-m)+(k-n) by intros; abel]
    rw [delta h,delta k,delta n,j,m,q]
    abel
  obtain ⟨x,y⟩ := same_sums sys _ _ _ _ _ _ zero
  obtain ⟨ad,be,cf,ac⟩ := six_word _ _ _ _ _ _ (down_ne ab h) (up_ne bc j)
    (down_ne cd k) (up_ne de m) (down_ne ef n) x y
  let z := up a + shift u v (dir b)
  have first : z - shift u v (dir b) = up a := add_sub_cancel_right _ _
  have second : z - shift u v (dir a) = up b := by
    unfold z
    have eq := delta h
    rw [sub_eq_sub_iff_add_eq_add] at eq
    rw [sub_eq_iff_eq_add,add_comm (up b),eq]
  have third : z - shift u v (dir c) = up e := by
    unfold z
    have eq := delta n
    rw [← be,← cf,q,sub_eq_sub_iff_add_eq_add] at eq
    rw [sub_eq_iff_eq_add,add_comm,eq]
  refine ⟨z,fun i => ?_⟩
  rw [hex_sides z (dir a) (dir b) (dir c) (down_ne ab h) (up_ne bc j) ac,
    first,second,third]
  have A : spinAt (up b) (dir c) = c := by rw [j,recover]
  have D : spinAt (up e) (dir a) = d := by rw [← m,ad,recover]
  have E : spinAt (up e) (dir b) = e := by rw [be,recover]
  have F : spinAt (up a) (dir c) = f := by rw [← q,cf,recover]
  rw [A,D,E,F,recover,recover]

end Kagome.Cover
