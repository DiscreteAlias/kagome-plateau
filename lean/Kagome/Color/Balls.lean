import Kagome.Color.Paths

/-! Volume bounds which still hold when the ball wraps. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset

variable {T : Type} [AddCommGroup T] [Fintype T] (u v x : T) (r : ℕ)

noncomputable def ball : Finset T := by
  classical
  exact univ.filter (Within u v x r)

theorem mem_ball (y : T) : y ∈ ball u v x r ↔ Within u v x r y := by
  classical
  simp [ball]

theorem translated : ball u v x r = (ball u v 0 r).map (Equiv.addLeft x).toEmbedding := by
  ext y
  rw [mem_ball,within_iff,mem_map]
  constructor
  · intro h
    exact ⟨y-x,(mem_ball _ _ _ _ _).mpr h,add_sub_cancel _ _⟩
  · rintro ⟨a,h,rfl⟩
    change Within u v 0 r (x+a-x)
    rw [add_sub_cancel_left]
    exact (mem_ball _ _ _ _ _).mp h

theorem volume : (ball u v x r).card = (ball u v 0 r).card := by
  rw [translated,card_map]

theorem ball_upper : (ball u v x r).card ≤ (2*r+1)^2 := by
  classical
  let b := Icc (-(r : ℤ)) (r : ℤ)
  let f (z : ℤ × ℤ) := x + (z.1 • u + z.2 • v)
  have sub : ball u v x r ⊆ (b ×ˢ b).image f := by
    intro y hy
    obtain ⟨a,c,ha,hc,_,e⟩ := ((mem_ball _ _ _ _ _).mp hy).lift
    refine mem_image.mpr ⟨(a,c),mem_product.mpr ⟨?_,?_⟩,e.symm⟩ <;>
      simp only [b,mem_Icc] <;> omega
  have card : b.card = 2*r+1 := by unfold b; rw [Int.card_Icc]; omega
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product,card,sq]))

theorem ball_cover (s : Finset T) (a : Finset T)
    (h : ∀ y ∈ a, ∃ z ∈ s, Within u v y r z) :
    a.card ≤ (ball u v 0 r).card * s.card := by
  classical
  have sub : a ⊆ s.biUnion (fun z => ball u v z r) := by
    intro y hy
    obtain ⟨z,hz,hzy⟩ := h y hy
    exact mem_biUnion.mpr ⟨z,hz,(mem_ball _ _ _ _ _).mpr hzy.symm⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply le_of_eq
  calc
    _ = ∑ _z ∈ s, (ball u v 0 r).card := sum_congr rfl (fun z _ => volume u v z r)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

end Kagome.Color
