import Kagome.Cover.Collar

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

open Kagome.Color.Bulk Kagome.Guide
variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable [Fintype T] {B : Tracks u v w} {x : T}
  (p : Paint u v) (Q : Flow B x cutoff)

omit [AddCommGroup T] [Fintype T] in
theorem three_sides (s : Finset (Site T)) : s.card ≤ 3 * (s.image up).card := by
  let cell := fun y : T => ({horizontal y,vertical y,diagonal y} : Finset (Site T))
  have cap (y) : (cell y).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
  have sub : s ⊆ (s.image up).biUnion cell := by
    intro e he
    refine mem_biUnion.mpr ⟨up e,mem_image_of_mem _ he,?_⟩
    simp only [cell,mem_insert,mem_singleton]
    exact (anchored _ _).mp rfl
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa [mul_comm] using (sum_le_card_nsmul (s.image up) (fun y => (cell y).card) 3
    (fun y _ => cap y))

noncomputable def losses (i : ℕ) :=
  w.filter (fun e => 0 < bill p Q (middle i) e)

noncomputable def amb (w : Finset (Site T)) (x : T) := ambiguities p w tau radius ∩ ball u v x outer

theorem anchor_cost (room : Margin B x cutoff) {i : ℕ} (hi : i < shellCount)
    (seed : Seed p w x) :
    ((losses p Q i).image up).card ≤
      9*2^40 * (shell p B x i).card + (amb (w := w) p x).card := by
  let D := (losses p Q i).image up
  let A := amb (w := w) p x
  have sub : (D \ A).card ≤ (ball u v 0 tau).card * ((shell p B x i).image Prod.fst).card := by
    apply ball_cover
    intro y hy
    obtain ⟨m,out⟩ := mem_sdiff.mp hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp m
    obtain ⟨h,t⟩ := mem_filter.mp he
    obtain ⟨f,hf,d⟩ := (charge p Q room hi seed h t).resolve_left out
    exact ⟨f.1,mem_image_of_mem _ hf,d⟩
  have v0 := (volume_upper u v 0 tau).trans (by decide : 1+3*tau*(tau+1) ≤ 9*2^40)
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right
    (sub.trans (Nat.mul_le_mul v0 card_image_le)) A.card)

theorem bill_sum (i : ℕ) :
    ∑ e ∈ w, bill p Q (middle i) e ≤ 18 * (((losses p Q i).image up).card : ℝ) := by
  have hi (e) (occ : e ∈ w) :
      bill p Q (middle i) e ≤ if 0 < bill p Q (middle i) e then 6 else 0 := by
    split
    · exact bill_cap p Q occ _
    · exact le_of_not_gt (by assumption)
  have h := sum_le_sum hi
  have step : ∑ e ∈ w, bill p Q (middle i) e ≤ ((losses p Q i).card : ℝ) * 6 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul] at h
    exact h
  have sides : ((losses p Q i).card : ℝ) ≤ 3 * (((losses p Q i).image up).card : ℝ) := by
    exact_mod_cast three_sides (losses p Q i)
  linarith only [step,sides]

theorem ambiguity_cost (x : T) :
    ((amb (w := w) p x).card : ℝ) ≤ window (ball u v 0 outer) (Z p w) x := by
  unfold amb
  rw [← window_count]
  exact sum_le_sum (fun y _ => le_add_of_nonneg_left (flag_bounds _ _).1)

theorem shell_cost (room : Margin B x cutoff) {i : ℕ} (hi : i < shellCount)
    (seed : Seed p w x) :
    ∑ e ∈ w, bill p Q (middle i) e ≤
      162*2^40 * ((shell p B x i).card : ℝ) +
        2^17 * window (ball u v 0 outer) (Z p w) x := by
  have cap : (((losses p Q i).image up).card : ℝ) ≤
      9*2^40 * ((shell p B x i).card : ℝ) + (amb (w := w) p x).card := by
    exact_mod_cast anchor_cost p Q room hi seed
  linarith only [cap,bill_sum p Q i,ambiguity_cost (w := w) p x,
    Nat.cast_nonneg (α := ℝ) (amb (w := w) p x).card]

end Kagome.Cover
