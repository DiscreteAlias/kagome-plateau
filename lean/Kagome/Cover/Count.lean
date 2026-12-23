import Kagome.Cover.Rigidity

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

open Kagome.Color.Bulk Kagome.Guide
variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable [Fintype T] (p : Paint u v) (A : Tiles u v w)

noncomputable def holes : Finset (Face T) := marked (fun f => ¬Full A f)

theorem is_hole (f : Face T) : f ∈ holes A ↔ ¬ Full A f := mem_marked _ _

noncomputable def crop (u v x : T) (b : ℕ) (S : Finset (Face T)) :=
  S ∩ (ball u v x b ×ˢ (univ : Finset Bool))

theorem in_crop (x : T) (b : ℕ) (S : Finset (Face T)) (f : Face T) :
    f ∈ crop u v x b S ↔ f ∈ S ∧ Within u v x b f.1 := by
  simp only [crop,mem_inter,mem_product,mem_ball,mem_univ,and_true]

theorem coverage (x : T) (m t b : ℕ) (room : m+t ≤ b) :
    (failures p w t ∩ ball u v x m).card ≤
      (ball u v 0 t).card * (crop u v x b (holes A)).card := by
  let S := crop u v x b (holes A)
  apply le_trans _ (Nat.mul_le_mul_left _ (card_image_le (s := S) (f := Prod.fst)))
  apply ball_cover
  intro y hy
  obtain ⟨fail,near⟩ := mem_inter.mp hy
  have d := (mem_ball _ _ _ _ _).mp near
  obtain ⟨z,hz,l,absent⟩ := hole_witness p A ((mem_marked (fun z => Failed p w z t) y).mp fail)
  refine ⟨z,mem_image.mpr ⟨(z,l),?_,rfl⟩,hz⟩
  exact (in_crop _ _ _ _).mpr ⟨(is_hole _ _).mpr absent,(d.append hz).mono room⟩

theorem coverage_hex (x : T) (m t b : ℕ) (room : m+t ≤ b) :
    (failures p w t ∩ ball u v x m).card ≤
      (1+3*t*(t+1)) * (crop u v x b (holes A)).card :=
  (coverage p A x m t b room).trans (Nat.mul_le_mul_right _ (volume_upper u v 0 t))

theorem shell_room (i : ℕ) : Bulk.inner + tau ≤ edge i := by
  unfold Bulk.inner edge radius tau
  omega

theorem shell_cover (x : T) (i : ℕ) :
    window (ball u v 0 Bulk.inner) (F p w) x ≤
      9 * 2^40 * ((crop u v x (edge i) (holes A)).card : ℝ) := by
  rw [F,window_count]
  have h := coverage_hex p A x _ _ _ (shell_room i)
  have c : 1+3*tau*(tau+1) ≤ 9*2^40 := by decide
  exact_mod_cast h.trans (Nat.mul_le_mul_right _ c)

/-- Exact type of the first field of ActiveBounds, without the second. -/
def Covered (p : Paint u v) (w : Finset (Site T)) (I : T → ℝ)
    (S : T → Finset (Face T)) : Prop :=
  ∀ i < shellCount, ∀ x, Active p w I x →
    window (ball u v 0 Bulk.inner) (F p w) x ≤ 9 * 2^40 * H p w I S i x

theorem covered_of_tiles (I : T → ℝ) (S : T → Finset (Face T))
    (h : ∀ x, I x = 0 → ∃ A : Tiles u v w, S x = holes A) : Covered p w I S := by
  intro i _ x active
  obtain ⟨A,e⟩ := h x active.1
  rw [H,if_pos active,holeCount,e]
  exact shell_cover p A x i

end Kagome.Cover
