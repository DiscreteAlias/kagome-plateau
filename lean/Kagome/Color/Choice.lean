import Kagome.Color.Tests

/-! Compare distances by their strict radius tests. This handles infinity
without a large numeric sentinel. Ties are resolved in order 0, 1, 2. -/
set_option autoImplicit false
namespace Kagome.Color
open Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] {u v : T} (p : Paint u v)
  (w : Finset (Site T)) (x : T)

def Failed (r : ℕ) : Prop := ¬ ∃ a, PassBall p w a x r

def Best (a : Hue) : Prop := ∀ r, (∃ b, PassBall p w b x r) → PassBall p w a x r

theorem compare_colors (a b : Hue) :
    (∀ r, PassBall p w a x r → PassBall p w b x r) ∨
    (∀ r, PassBall p w b x r → PassBall p w a x r) := by
  by_cases h : ∀ r, PassBall p w a x r → PassBall p w b x r
  · exact .inl h
  push Not at h
  obtain ⟨r,ha,hb⟩ := h
  exact .inr fun s hs => ha.shrink (le_of_not_gt fun e => hb (hs.shrink e.le))

theorem best_exists : ∃ a, Best p w x a := by
  have pair (a b : Hue) : ∃ d, ∀ r, PassBall p w a x r ∨ PassBall p w b x r →
      PassBall p w d x r := by
    rcases compare_colors p w x a b with h|h
    · exact ⟨b,fun r k => k.elim (h r) id⟩
    · exact ⟨a,fun r k => k.elim id (h r)⟩
  obtain ⟨c,h⟩ := pair 0 1
  obtain ⟨d,k⟩ := pair c (-1)
  refine ⟨d,?_⟩
  rintro r ⟨a,ha⟩
  rcases hues a with rfl|rfl|rfl
  · exact k r (.inl (h r (.inl ha)))
  · exact k r (.inl (h r (.inr ha)))
  · exact k r (.inr ha)

/-- First maximizing color, defined for every word. -/
noncomputable def chosen : Hue := by
  classical
  exact if Best p w x 0 then 0 else if Best p w x 1 then 1 else -1

theorem chosen_best : Best p w x (chosen p w x) := by
  unfold chosen
  split
  · assumption
  split
  · assumption
  obtain ⟨a,h⟩ := best_exists p w x
  rcases hues a with rfl|rfl|rfl <;> first | assumption | contradiction

theorem chosen_pass (r : ℕ) :
    PassBall p w (chosen p w x) x r ↔ ¬ Failed p w x r := by
  unfold Failed
  rw [not_not]
  exact ⟨fun h => ⟨_,h⟩,chosen_best p w x r⟩

theorem tie_first (a : Hue) (h : Best p w x a) : (chosen p w x).val ≤ a.val := by
  have ord : ∀ b : Hue, (0 : Hue).val ≤ b.val ∧ (b ≠ 0 → (1 : Hue).val ≤ b.val) := by decide
  unfold chosen
  split
  · exact (ord a).1
  rename_i no
  split
  · exact (ord a).2 (fun e => no (e ▸ h))
  rename_i no'
  rcases hues a with rfl|rfl|rfl
  · contradiction
  · contradiction
  · exact le_rfl

theorem nearest_failed (a : Hue) (r : ℕ) :
    (∃ y, Within u v x r y ∧ ¬ Pass p w a y) ↔ ¬ PassBall p w a x r := by
  unfold PassBall
  push Not
  rfl

theorem maximal_distance (r : ℕ) :
    (∃ y, Within u v x r y ∧ ¬ Pass p w (chosen p w x) y) ↔
      ∀ a, ∃ y, Within u v x r y ∧ ¬ Pass p w a y := by
  simp_rw [nearest_failed]
  rw [chosen_pass,not_not,Failed,not_exists]

theorem best_global (g : Generated u v) {a : Hue} (h : Global p w a) (b : Hue) :
    Best p w x b ↔ Global p w b := by
  rw [global_iff p w b x g]
  exact ⟨fun k r => k r ⟨a,(global_iff p w a x g).mp h r⟩,fun k r _ => k r⟩

theorem constant_choice (g : Generated u v) {a : Hue} (h : Global p w a) (y : T) :
    chosen p w x = chosen p w y := by
  classical
  unfold chosen
  simp only [best_global p w _ g h]

theorem failed_iff (r : ℕ) :
    Failed p w x r ↔ ∀ a, ∃ y, Within u v x r y ∧ ¬ Pass p w a y := by
  simp_rw [nearest_failed]
  exact not_exists

variable {p w x} {r s : ℕ}

theorem Failed.mono (h : Failed p w x r) (le : r ≤ s) : Failed p w x s :=
  fun ⟨a,ha⟩ => h ⟨a,ha.shrink le⟩

theorem Failed.shift {y : T} (h : Failed p w x r) (d : Within u v y s x) :
    Failed p w y (s+r) :=
  fun ⟨a,ha⟩ => h ⟨a,fun z hz => ha z (d.append hz)⟩

end Kagome.Color
