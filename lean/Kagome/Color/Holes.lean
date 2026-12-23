import Kagome.Color.Scales

/-! Use one set of hole faces for each center at all radii.
Construction of these sets from routed patches is a separate obligation. -/
set_option autoImplicit false
namespace Kagome.Color.Bulk
open Finset Kagome.Projection.Periodic Kagome.Guide

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} (p : Paint u v) (w : Finset (Site T))

noncomputable def F := flag (failures p w tau)
noncomputable def Z (x : T) := flag (switches p w tau) x + flag (ambiguities p w tau radius) x
noncomputable def D (x : T) : ℝ := signed p w x

theorem F_bounds (x : T) : 0 ≤ F p w x ∧ F p w x ≤ 1 := flag_bounds _ _
theorem Z_pos (x : T) : 0 ≤ Z p w x :=
  add_nonneg (flag_bounds _ _).1 (flag_bounds _ _).1

theorem Z_count :
    (∑ x, Z p w x) = ((switches p w tau).card : ℝ) + (ambiguities p w tau radius).card := by
  simp [Z,flag,sum_add_distrib]

def Seed (x : T) : Prop := ∃ y, Within u v x (radius+4) y ∧ Failed p w y tau

theorem seed_one (x : T) (h : Seed p w x) :
    1 ≤ window (ball u v 0 outer) (F p w) x := by
  obtain ⟨y,d,f⟩ := h
  rw [F,window_count]
  have m : y ∈ failures p w tau := (mem_marked _ _).mpr f
  have near : y ∈ ball u v x outer :=
    (mem_ball _ _ _ _ _).mpr (d.mono (by decide))
  have pos := card_pos.mpr (show (failures p w tau ∩ ball u v x outer).Nonempty from
    ⟨y,mem_inter.mpr ⟨m,near⟩⟩)
  exact_mod_cast (show 1 ≤ _ from pos)

theorem unseeded_zero (x : T) (clear : ¬ Seed p w x) :
    window (ball u v 0 inner) (F p w) x = 0 := by
  rw [window_eq]
  apply sum_eq_zero
  intro y hy
  apply if_neg
  intro hf
  exact clear ⟨y,((mem_ball _ _ _ _ _).mp hy).mono (by decide),
    (mem_marked (fun z => Failed p w z tau) y).mp hf⟩

theorem unseeded_cost (x : T) (clear : ¬ Seed p w x) (i : ℕ) (hi : i < shellCount) :
    -(2:ℝ)^17 * window (ball u v 0 outer) (Z p w) x ≤
      window (ball u v 0 (middle i)) (D p w) x := by
  have h := (scale_bounds hi).2.2.2
  have safe (y) (d : Within u v x (middle i+2) y) : ¬ Failed p w y tau :=
    fun bad => clear ⟨y,d.mono h.1,bad⟩
  apply le_trans _ (unseeded p w tau x (middle i) outer (le_trans h.1 h.2) safe)
  have sw : 0 ≤ window (ball u v 0 outer) (flag (switches p w tau)) x :=
    sum_nonneg fun _ _ => (flag_bounds _ _).1
  have z : window (ball u v 0 outer) (flag (switches p w tau)) x ≤
      window (ball u v 0 outer) (Z p w) x :=
    sum_le_sum fun _ _ => le_add_of_nonneg_right (flag_bounds _ _).1
  linarith only [sw,z]

variable (I : T → ℝ) (holes : T → Finset (Face T))

def Active (x : T) : Prop := I x = 0 ∧ Seed p w x

noncomputable def holeCount (u v : T) (holes : T → Finset (Face T)) (i : ℕ) (x : T) : ℝ :=
  ((holes x ∩ (ball u v x (edge i) ×ˢ (univ : Finset Bool))).card : ℝ)

noncomputable def H (i : ℕ) (x : T) : ℝ := by
  classical
  exact if Active p w I x then holeCount u v holes i x else 0

theorem H_pos (i : ℕ) (x : T) : 0 ≤ H p w I holes i x := by
  unfold H holeCount
  split <;> positivity

theorem last (x : T) :
    H p w I holes shellCount x ≤
      2 * (ball u v 0 outer).card * window (ball u v 0 outer) (F p w) x := by
  unfold H
  split
  · rename_i active
    have a := seed_one p w x active.2
    have b : holeCount u v holes shellCount x ≤ 2 * (ball u v 0 outer).card := by
      have sub : holes x ∩ (ball u v x (edge shellCount) ×ˢ (univ : Finset Bool)) ⊆
          (ball u v x outer ×ˢ (univ : Finset Bool)) := by
        rw [end_shell]
        exact (inter_subset_right).trans (product_subset_product
          (ball_mono _ _ _ (by decide)) (Subset.refl _))
      have count := card_le_card sub
      rw [card_product,card_univ,Fintype.card_bool,volume u v x outer,mul_comm] at count
      unfold holeCount
      exact_mod_cast count
    exact b.trans (le_mul_of_one_le_right (by positivity) a)
  · have h : 0 ≤ window (ball u v 0 outer) (F p w) x :=
      sum_nonneg fun _ _ => (F_bounds _ _ _).1
    positivity

end Kagome.Color.Bulk
