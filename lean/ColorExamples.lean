import Kagome

/-! Optional worked examples for readers. This file is a client of the
checked library. No code in Kagome imports it. -/
set_option autoImplicit false
open Finset Kagome.Color Kagome.Projection.Periodic

-- The 72-spin example uses T = ℤ/24, with steps 1 and 5.
-- Each residue occurs as a horizontal translate of the origin.
example : Generated (1 : ZMod 24) 5 := by
  intro x
  refine ⟨x.val, 0, ?_⟩
  simp [zsmul_eq_mul]

example : SystoleAtLeast (1 : ZMod 24) 5 5 := by
  intro a b per nz
  have h : ((a + 5*b : ℤ) : ZMod 24) = 0 := by
    push_cast
    simpa only [zsmul_eq_mul, mul_one, mul_comm (b : ZMod 24)] using per
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  omega

private def paint24 : Paint (1 : ZMod 24) 5 :=
  (⟨(ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3)).toAddMonoidHom,
    by decide, by decide⟩ : Paint (1 : ZMod 24) 5)

example : Compatible (1 : ZMod 24) 5 := paint_compatible paint24

example : Fintype.card (Site (ZMod 24)) = 72 := by
  rw [spins paint24,packing,ZMod.card]

-- All nine-flip words have the same signed sum, including the word below.
example (w : Finset (Site (ZMod 24))) (k : w.card = 9) :
    (∑ x, signed paint24 w x) = -6 := by
  apply one_extra
  rw [packing,ZMod.card,k]

example :
    (∑ x, signed paint24 (insert (vertical 0) ((fiber paint24 0).image horizontal)) x) = -6 := by
  apply one_extra
  have inj : Function.Injective (horizontal (T := ZMod 24)) := by
    intro x y eq
    exact Sum.inl.inj eq
  have off : vertical 0 ∉ (fiber paint24 0).image horizontal := by simp [horizontal,vertical]
  rw [card_insert_of_notMem off,card_image_of_injective _ inj,fiber_size]

-- For every compatible shape, the horizontal word used above (before the
-- insertion) passes both colors 0 and 1. The convention for ties chooses 0.
section
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} (p : Paint u v)

example : Global p ((fiber p 0).image horizontal) 0 ∧
    Global p ((fiber p 0).image horizontal) 1 := by
  rw [two_global_iff (by decide : (0 : Hue) ≠ 1)]
  constructor
  · intro y hy
    have step (z : T) (hz : p.hue z = 0) : p.hue (z+u) = 1 := by
      rw [map_add,hz,p.east,zero_add]
    rcases hy with hy|hy
    · refine ⟨horizontal y, ⟨mem_image_of_mem _ (by simp [fiber,hy]), Or.inl rfl⟩, ?_⟩
      rintro e ⟨he,te⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp he
      have hz0 := (mem_filter.mp hz).2
      change y = z ∨ y = z+u at te
      rcases te with rfl|rfl
      · rfl
      · exact False.elim (zero_ne_one (α := Hue) (hy.symm.trans (step _ hz0)))
    · have left : p.hue (y-u) = 0 := by rw [map_sub,hy,p.east,sub_self]
      refine ⟨horizontal (y-u), ⟨mem_image_of_mem _ (by simp [fiber,left]),
        Or.inr (sub_add_cancel y u).symm⟩, ?_⟩
      rintro e ⟨he,te⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp he
      have hz0 := (mem_filter.mp hz).2
      change y = z ∨ y = z+u at te
      rcases te with rfl|rfl
      · exact False.elim (zero_ne_one (α := Hue) (hz0.symm.trans hy))
      · rw [add_sub_cancel_right]
  · intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    have hz0 := (mem_filter.mp hz).2
    exact Or.inl ⟨hz0,show p.hue (z+u) = 1 by rw [map_add,hz0,p.east,zero_add]⟩

end
