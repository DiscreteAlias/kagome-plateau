import Kagome.Plateau.Result

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! An exclusive word for each crystal. Nonzero overlap on some other
words is harmless. Linear independence does not classify the full kernel. -/
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T)
  (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1) (a : Color3)

def selectEdge (x z : T) : Spins T :=
  if z = x then .inr (.inl z) else .inl z

omit [AddCommGroup T] [Fintype T] in
theorem select_inj (x : T) : Function.Injective (selectEdge x) := by
  intro y z eq
  have h (w : T) : Projection.Periodic.up (selectEdge x w) = w := by
    unfold selectEdge
    split <;> rfl
  exact (h y).symm.trans ((congrArg Projection.Periodic.up eq).trans (h z))

include hu hv in
theorem exclusive (two : 2 ≤ (cellsOf χ a).card) :
    ∃ w, periodicState u v χ a w ≠ 0 ∧ ∀ b, b ≠ a → periodicState u v χ b w = 0 := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  have fx : χ x = a := (mem_filter.mp hx).2
  have fy : χ y = a := (mem_filter.mp hy).2
  let w := (cellsOf χ a).image (selectEdge x)
  let tag := trap (fun t => χ t = a) (source u v) (target u v)
  have place (t : T) (m : t ∈ cellsOf χ a) : tag (selectEdge x t) = some t := by
    have f : χ t = a := (mem_filter.mp m).2
    unfold selectEdge
    split <;> simp [tag,trap,source,target,f,hv]
  have image : w.image tag = (cellsOf χ a).image some := by
    unfold w
    rw [image_image]
    exact image_congr place
  have ok : Admissible tag (cellsOf χ a).card w := by
    have cw : w.card = (cellsOf χ a).card := card_image_of_injective _ (select_inj _)
    rw [Admissible,image,cw,card_image_of_injective _ (show Function.Injective (@some T) from
      fun _ _ h => Option.some.inj h)]
    simp
  refine ⟨w,?_,?_⟩
  · have good : crystal u v χ a w ≠ 0 := by
      unfold crystal productState
      rw [if_pos ok]
      exact prod_ne_zero_iff.mpr fun e _ => sign_ne _ _ _
    have factor : unitFactor (crystal u v χ a) ≠ 0 := by
      unfold unitFactor
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (size_pos (crystal_ne u v χ a))).ne')
    exact mul_ne_zero factor good
  intro b diff
  have mx : (Sum.inr (Sum.inl x) : Spins T) ∈ w :=
    mem_image.mpr ⟨x,hx,if_pos rfl⟩
  have my : (Sum.inl y : Spins T) ∈ w := mem_image.mpr ⟨y,hy,if_neg ne.symm⟩
  have no : crystal u v χ b w = 0 := by
    by_cases l : a + 1 = b
    · have other : a + (-1:Color3) ≠ b := by
        intro e
        exact (by decide : (-1:Color3) ≠ 1) (add_left_cancel (e.trans l.symm))
      apply off_color _ _ _ _ mx
      simp [trap,source,target,fx,hv,other,Ne.symm diff]
    · apply off_color _ _ _ _ my
      simp [trap,source,target,fy,hu,l,Ne.symm diff]
  simp [periodicState,no]

include hu hv in
theorem independent (sys : Long u v (100*2^100)) :
    LinearIndependent ℂ (periodicState u v χ) := by
  have enough (b : Color3) : 2 ≤ (cellsOf χ b).card := by
    have per : (Fintype.card T : ℤ) • u + (0:ℤ) • v = 0 := by
      rw [zero_smul,add_zero,natCast_zsmul,card_nsmul_eq_zero]
    have n : 0 < Fintype.card T := Fintype.card_pos
    have bound := sys _ _ per (Or.inl (by omega))
    have h := cell_count u χ hu b
    omega
  rw [Fintype.linearIndependent_iff]
  intro f eq b
  obtain ⟨w,on,off⟩ := exclusive u v χ hu hv b (enough b)
  have atw := congrFun eq w
  rw [sum_apply,sum_eq_single_of_mem b (mem_univ b)] at atw
  · exact (mul_eq_zero.mp atw).resolve_right on
  · intro i _ h
    rw [Pi.smul_apply,off i h,smul_zero]

end Kagome.Plateau
