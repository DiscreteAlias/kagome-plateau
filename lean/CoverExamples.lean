import Kagome

/-! An optional client using the actual bulk radius. The arguments reason
symbolically and never enumerate the finite lattice or its word space. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
open Finset Kagome.Color Kagome.Color.Bulk Kagome.Cover
open Kagome.Projection.Periodic Kagome.Spin Kagome.Guide

private abbrev L : ℕ := 102*radius
local instance : NeZero L := ⟨by decide⟩
private abbrev G := ZMod L × ZMod L
private def u : G := (1,0)
private def v : G := (0,1)
private def reduce3 := ZMod.castHom (by decide : 3 ∣ L) (ZMod 3)

private def colors : Paint u v where
  hue := {
    toFun := fun g => reduce3 g.1 - reduce3 g.2
    map_zero' := by simp
    map_add' := by intros; simp; abel
  }
  east := by simp [u]
  north := by simp [v]

example : Generated u v := by
  rintro ⟨a,b⟩
  refine ⟨a.val,b.val,?_⟩
  ext <;> simp [u,v,zsmul_eq_mul]

example : Compatible u v := paint_compatible colors

private theorem periods : SystoleAtLeast u v (100*radius) := by
  intro a b eq nz
  have a0 : (a : ZMod L) = 0 := by
    simpa [u,v,zsmul_eq_mul] using congrArg Prod.fst eq
  have b0 : (b : ZMod L) = 0 := by
    simpa [u,v,zsmul_eq_mul] using congrArg Prod.snd eq
  have da := (ZMod.intCast_zmod_eq_zero_iff_dvd a L).mp a0
  have db := (ZMod.intCast_zmod_eq_zero_iff_dvd b L).mp b0
  have le : 100*radius ≤ (L : ℤ).natAbs := by decide
  rcases nz with h|h
  · have := Int.natAbs_le_of_dvd_ne_zero da h
    omega
  · have := Int.natAbs_le_of_dvd_ne_zero db h
    omega

-- Construct one normalized state with exactly q+1 flips on this host.
example : ∃ ψ : State (Site G), Sector (packing G + 1) ψ ∧ mass ψ = 1 ∧
    6 + meanCount (fun w => Complex.normSq (ψ w)) (F colors) / 2^52 ≤
      2^21 * meanCount (fun w => Complex.normSq (ψ w)) (Z colors) +
      2^11 * meanCount (fun w => Complex.normSq (ψ w)) (I periods) := by
  let w := insert (vertical 0) ((fiber colors 0).image horizontal)
  have card : w.card = packing G + 1 := by
    have inj : Function.Injective (horizontal (T := G)) := by
      intro x y eq
      exact Sum.inl.inj eq
    have off : vertical 0 ∉ (fiber colors 0).image horizontal := by simp [horizontal,vertical]
    unfold w
    rw [card_insert_of_notMem off,card_image_of_injective _ inj,fiber_size]
  have hk : Sector (packing G + 1) (ket w) := by
    intro t ne
    have diff : t ≠ w := fun h => ne ((congrArg Finset.card h).trans card)
    exact if_neg diff
  exact ⟨ket w,hk,ket_mass w,one_flip_D colors periods _ hk (ket_mass w)⟩
