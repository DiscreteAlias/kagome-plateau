import Kagome.Color.Hexagon

/-! Match the walk metric to the image of a plane hexagon. Projection
can only decrease volume, and a systole greater than 2r prevents collisions. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] (u v : T)

theorem plane_walk (r : ℕ) (a b : ℤ) (ha : a.natAbs ≤ r) (hb : b.natAbs ≤ r)
    (hc : (a+b).natAbs ≤ r) : Within u v 0 r (a • u + b • v) := by
  induction r generalizing a b with
  | zero =>
    rw [show a = 0 by omega,show b = 0 by omega,zero_smul,zero_smul,add_zero]
    exact .here _
  | succ r ih =>
    by_cases h : a > 0
    · by_cases k : b < 0
      · refine .step (ih (a-1) (b+1) (by omega) (by omega) (by omega)) ?_
        refine .inr (.inr (.inr (.inr (.inl ?_))))
        rw [sub_smul,add_smul,one_smul,one_smul]
        abel
      · refine .step (ih (a-1) b (by omega) (by omega) (by omega)) (.inl ?_)
        rw [sub_smul,one_smul]
        abel
    by_cases h' : a < 0
    · by_cases k : b > 0
      · refine .step (ih (a+1) (b-1) (by omega) (by omega) (by omega)) ?_
        refine .inr (.inr (.inr (.inr (.inr ?_))))
        rw [add_smul,sub_smul,one_smul,one_smul]
        abel
      · refine .step (ih (a+1) b (by omega) (by omega) (by omega)) (.inr (.inl ?_))
        rw [add_smul,one_smul]
        abel
    by_cases k : b > 0
    · refine .step (ih a (b-1) (by omega) (by omega) (by omega)) (.inr (.inr (.inl ?_)))
      rw [sub_smul,one_smul]
      abel
    by_cases l : b < 0
    · refine .step (ih a (b+1) (by omega) (by omega) (by omega)) (.inr (.inr (.inr (.inl ?_))))
      rw [add_smul,one_smul]
      abel
    rw [show a = 0 by omega,show b = 0 by omega,zero_smul,zero_smul,add_zero]
    exact .here _

def location (z : ℤ × ℤ) : T := z.1 • u + z.2 • v

variable [Fintype T]

theorem ball_image [DecidableEq T] (r : ℕ) :
    ball u v 0 r = (hexagon r).image (location u v) := by
  ext y
  rw [mem_ball,mem_image]
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,hc,e⟩ := h.lift
    rw [zero_add] at e
    exact ⟨(a,b),(mem_hexagon _ _ _).mpr ⟨ha,hb,hc⟩,e.symm⟩
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    obtain ⟨ha,hb,hc⟩ := (mem_hexagon _ _ _).mp h
    exact plane_walk u v r a b ha hb hc

theorem volume_upper (x : T) (r : ℕ) :
    (ball u v x r).card ≤ 1 + 3*r*(r+1) := by
  classical
  rw [volume,ball_image,← hexagon_size]
  exact card_image_le

variable {u v} {r s : ℕ}

omit [Fintype T] in
theorem lift_injective (sys : SystoleAtLeast u v s) (small : 2*r < s) :
    Set.InjOn (location u v) ↑(hexagon r) := by
  rintro ⟨a,b⟩ hx ⟨c,d⟩ hy eq
  obtain ⟨ha,hb,h₁⟩ := (mem_hexagon _ _ _).mp hx
  obtain ⟨hc,hd,h₂⟩ := (mem_hexagon _ _ _).mp hy
  have z : (a-c) • u + (b-d) • v = 0 := by
    rw [sub_smul,sub_smul,sub_add_sub_comm,sub_eq_zero]
    exact eq
  have := sys _ _ z
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem volume_exact (sys : SystoleAtLeast u v s) (small : 2*r < s) (x : T) :
    (ball u v x r).card = 1 + 3*r*(r+1) := by
  classical
  rw [volume,ball_image,card_image_of_injOn (lift_injective sys small),hexagon_size]

end Kagome.Color
