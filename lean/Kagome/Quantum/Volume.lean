import Kagome.Quantum.Annuli
import Kagome.Color.Volume

/-! Cover balls in the quotient by projecting a sixteen-square cover.
Use the bound to cancel the dependence on the number of possible centers. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

def offsets (m : ℤ) : Finset ℤ := {3*m,m,-m,-3*m}

theorem four_offsets (m : ℤ) : (offsets m).card ≤ 4 := by
  unfold offsets
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (by simp)))))

theorem near_offset (m : ℕ) (x : ℤ) (h : x.natAbs ≤ 4*m) :
    ∃ a ∈ offsets m, (x-a).natAbs ≤ m := by
  by_cases i : x ≥ 2*(m:ℤ)
  · exact ⟨3*m,by simp [offsets],by omega⟩
  by_cases j : 0 ≤ x
  · exact ⟨m,by simp [offsets],by omega⟩
  by_cases k : -(2*(m:ℤ)) ≤ x
  · exact ⟨-(m:ℤ),by simp [offsets],by omega⟩
  exact ⟨-3*m,by simp [offsets],by omega⟩

variable {T : Type} [AddCommGroup T] [Fintype T] (u v : T)

/-- A projected cover still works even if several of its centers coincide. -/
theorem sixteen (m : ℕ) :
    (ball u v 0 (4*m)).card ≤ 16 * (ball u v 0 (2*m)).card := by
  classical
  let S := ((offsets m) ×ˢ (offsets m)).image (location u v)
  have size : S.card ≤ 16 := by
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul (four_offsets _) (four_offsets _)
  rw [mul_comm 16]
  refine le_trans (ball_cover u v (2*m) S _ ?_) (Nat.mul_le_mul_left _ size)
  intro y hy
  obtain ⟨a,b,ha,hb,_,e⟩ := ((mem_ball _ _ _ _ _).mp hy).lift
  obtain ⟨x,hx,ex⟩ := near_offset m a ha
  obtain ⟨z,hz,ez⟩ := near_offset m b hb
  refine ⟨location u v (x,z),mem_image_of_mem _ (mem_product.mpr ⟨hx,hz⟩),?_⟩
  apply Within.symm
  rw [within_iff,e]
  have w := plane_walk u v (2*m) (a-x) (b-z) (by omega) (by omega) (by omega)
  rw [sub_smul,sub_smul] at w
  simpa only [location,zero_add,add_sub_add_comm] using w

noncomputable def vol (t : ℕ) : ℝ := (ball u v 0 t).card

theorem vol_pos (t : ℕ) : 0 < vol u v t := by
  unfold vol
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨0,(mem_ball _ _ _ _ _).mpr (.here _)⟩)

theorem vol_ratio (j : ℕ) :
    vol u v (scale j / 4) ≤ 16 * vol u v (scale j / 8) := by
  let m := 2^(16+j)
  have e : scale j = 16*m := by
    rw [scale,show 20+j = 4+(16+j) by omega,pow_add]
    rfl
  rw [e,show 16*m/4 = 4*m by omega,show 16*m/8 = 2*m by omega]
  unfold vol
  exact_mod_cast sixteen u v m

theorem center_factor (j : ℕ) : 36 / vol u v (scale j / 8) * vol u v (scale j / 4) ≤ 576 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (vol_pos _ _ _)]
  linarith only [vol_ratio u v j]

variable [DecidableEq T]
  {u v : T} {p : Paint u v} {y : T} {a b : Hue} {t r : ℕ}
  (g : Root p y t r a b)
theorem fee_le : 6 / (nfree g : ℝ) ≤ 36 / vol u v (t/8) := by
  have pos : (0:ℝ) < nfree g := Nat.cast_pos.mpr (sufficient g).1
  rw [div_le_div_iff₀ pos (vol_pos _ _ _)]
  have cap : vol u v (t/8) ≤ 6 * (nfree g : ℝ) := by
    unfold vol
    exact_mod_cast supply_volume g
  linarith only [cap]

end Kagome.Quantum
