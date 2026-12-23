import Kagome.Cover.Cost

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

open Kagome.Color.Bulk Kagome.Guide
variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable [Fintype T] {B : Tracks u v w} {x : T}
  (p : Paint u v) (Q : Flow B x cutoff)

theorem crop_mono (S : Finset (Face T)) {a b : ℕ} (le : a ≤ b) :
    crop u v x a S ⊆ crop u v x b S := by
  intro f h
  obtain ⟨m,t⟩ := (in_crop _ _ _ _).mp h
  exact (in_crop _ _ _ _).mpr ⟨m,t.mono le⟩

theorem shell_size (B : Tracks u v w) (x : T) (i : ℕ) :
    ((shell p B x i).card : ℝ) =
      ((crop u v x (edge (i+1)) (holes (tiles p B x cutoff))).card : ℝ) -
        ((crop u v x (edge i) (holes (tiles p B x cutoff))).card : ℝ) := by
  have le := crop_mono (u := u) (v := v) (x := x) (holes (tiles p B x cutoff))
    (show edge i ≤ edge (i+1) by unfold edge tau; omega)
  rw [shell,card_sdiff_of_subset le,Nat.cast_sub (card_le_card le)]

include Q in
theorem compare_loads (room : Margin B x cutoff) {i : ℕ} (hi : i < shellCount)
    (seed : Seed p w x) :
    ((crop u v x (edge i) (holes (tiles p B x cutoff))).card : ℝ) / 4 -
      162*2^40 * ((shell p B x i).card : ℝ) -
      2^17 * window (ball u v 0 outer) (Z p w) x ≤
        window (ball u v 0 (middle i)) (D p w) x := by
  have h := shortfall p Q room (box u v x (middle i))
  have lower : ((crop u v x (edge i) (holes (tiles p B x cutoff))).card : ℝ) / 4 ≤
      ∑ f ∈ box u v x (middle i), (1 - received Q f) :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (crop_mono _ (show edge i ≤ middle i by unfold middle; omega)))) (by norm_num)) h
  rw [sum_deficit p Q]
  linarith only [lower,shell_cost p Q room hi seed]

variable (fit : Fits u v (6*radius) (6*radius)) (w : Finset (Site T))
    (P : Plan (squares fit) w)

theorem square_compare :
    Compare p w (Kagome.Projection.events (squares fit) w) (missing p (squares fit) w P cutoff) := by
  intro i hi y active
  have room := square_margin w fit P y active.1
  obtain ⟨flow⟩ := flow_exists p (no_short fit 4 (by decide) (by decide)) room
  have h := compare_loads p flow room hi active.2
  rw [shell_size] at h
  rw [H,if_pos active,H,if_pos active,holeCount,holeCount,missing_eq p _ _ _ _ _ active.1]
  exact h

theorem physical_active :
    ActiveBounds p w (Kagome.Projection.events (squares fit) w)
      (missing p (squares fit) w P cutoff) :=
  (active_iff p _ _ _ _).mpr (square_compare p fit w P)

end Kagome.Cover
