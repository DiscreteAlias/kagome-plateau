import Kagome.Plateau.Independent

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! The open sample has free boundaries. Down triangles use base cells z,
z + u and z + v. Any two retained cells force the base to be retained,
so their forward steps never cross the seam of the padded host. -/

variable {x y : ℕ}

theorem index_iff (i : ZMod (pad x)) : i ∈ indices (pad x) x ↔ i.val < x := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    have a := mem_range.mp hk
    rwa [ZMod.val_natCast,Nat.mod_eq_of_lt (a.trans (larger x).1)]
  · exact fun h => mem_image.mpr ⟨i.val,mem_range.mpr h,ZMod.natCast_zmod_val i⟩

theorem no_wrap (i : ZMod (pad x)) (hi : i.val < x) : (i+1).val = i.val + 1 := by
  have h := (larger x).1
  have one : (1 : ZMod (pad x)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_add_of_lt (by omega),one]

theorem down_base (z : Host x y)
    (hu : z + right (pad x) (pad y) ∈ rectangle (pad x) (pad y) x y)
    (hv : z + above (pad x) (pad y) ∈ rectangle (pad x) (pad y) x y) :
    z ∈ rectangle (pad x) (pad y) x y := by
  apply mem_product.mpr
  constructor
  · simpa [above] using (mem_product.mp hv).1
  · simpa [right] using (mem_product.mp hu).2

theorem seam (z : Host x y)
    (h : z ∈ rectangle (pad x) (pad y) x y ∨
      z + right (pad x) (pad y) ∈ rectangle (pad x) (pad y) x y ∧
      z + above (pad x) (pad y) ∈ rectangle (pad x) (pad y) x y) :
    (z + right (pad x) (pad y)).1.val = z.1.val + 1 ∧
    (z + above (pad x) (pad y)).2.val = z.2.val + 1 := by
  have m := mem_product.mp (h.elim id fun a => down_base z a.1 a.2)
  exact ⟨no_wrap _ ((index_iff _).mp m.1),no_wrap _ ((index_iff _).mp m.2)⟩

end Kagome.Plateau
