import Kagome.Color.Periods

/-! Closed balls for the six triangular steps. The predicate counts at
most r edges, so passing radius zero includes the base point. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset

variable {T : Type} [AddCommGroup T] (u v : T)

def Adj (x y : T) : Prop :=
  y = x+u ∨ y = x-u ∨ y = x+v ∨ y = x-v ∨ y = x+u-v ∨ y = x+v-u

inductive Within (x : T) : ℕ → T → Prop
  | here (r : ℕ) : Within x r x
  | step {r : ℕ} {y z : T} : Within x r y → Adj u v y z → Within x (r+1) z

variable {u v} {x y z : T} {r s : ℕ}

theorem Adj.symm (h : Adj u v x y) : Adj u v y x := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Adj]

theorem Adj.shift (h : Adj u v x y) (d : T) : Adj u v (d+x) (d+y) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Adj,add_assoc,add_sub_assoc]

theorem Adj.one (h : Adj u v x y) : Within u v x 1 y :=
  Within.step (.here 0) h

theorem Within.zero (h : Within u v x 0 y) : x = y := by cases h; rfl

theorem Within.mono (h : Within u v x r y) (le : r ≤ s) : Within u v x s y := by
  induction h generalizing s with
  | here => exact .here _
  | @step n a b _ e ih =>
    cases s with
    | zero => omega
    | succ k => exact .step (ih (by omega)) e

theorem Within.append (h : Within u v x r y) (e : Within u v y s z) :
    Within u v x (r+s) z := by
  induction e with
  | here => exact h.mono (by omega)
  | step _ a ih => exact .step ih a

theorem Within.symm (h : Within u v x r y) : Within u v y r x := by
  induction h with
  | here => exact .here _
  | @step n a b _ e ih => rw [add_comm n]; exact e.symm.one.append ih

theorem Within.shift (h : Within u v x r y) (d : T) : Within u v (d+x) r (d+y) := by
  induction h with
  | here => exact .here _
  | step _ e ih => exact .step ih (e.shift d)

theorem within_iff : Within u v x r y ↔ Within u v 0 r (y-x) := by
  constructor
  · intro h
    simpa only [sub_eq_add_neg,neg_add_cancel,add_comm (-x) y] using h.shift (-x)
  · intro h
    simpa only [add_zero,add_sub_cancel] using h.shift x

theorem reachable (g : Generated u v) (x y : T) : ∃ r, Within u v x r y := by
  obtain ⟨a,b,hab⟩ := g (y-x)
  suffices h : ∃ r, Within u v 0 r (a • u + b • v) by
    obtain ⟨r,hr⟩ := h
    exact ⟨r,within_iff.mpr (hab.symm ▸ hr)⟩
  clear hab
  have horizontal : ∃ r, Within u v 0 r (a • u) := by
    induction a using Int.induction_on with
    | zero => rw [zero_smul]; exact ⟨0,.here _⟩
    | succ i ih =>
      obtain ⟨r,h⟩ := ih
      rw [add_smul,one_smul]
      exact ⟨r+1,.step h (.inl rfl)⟩
    | pred i ih =>
      obtain ⟨r,h⟩ := ih
      rw [sub_smul,one_smul]
      exact ⟨r+1,.step h (.inr (.inl rfl))⟩
  induction b using Int.induction_on with
  | zero => rw [zero_smul,add_zero]; exact horizontal
  | succ i ih =>
    obtain ⟨r,h⟩ := ih
    rw [add_smul,one_smul,← add_assoc]
    exact ⟨r+1,.step h (.inr (.inr (.inl rfl)))⟩
  | pred i ih =>
    obtain ⟨r,h⟩ := ih
    rw [sub_smul,one_smul,← add_sub_assoc]
    exact ⟨r+1,.step h (.inr (.inr (.inr (.inl rfl))))⟩

theorem Adj.lift (h : Adj u v x y) :
    ∃ a b : ℤ, a.natAbs ≤ 1 ∧ b.natAbs ≤ 1 ∧ (a+b).natAbs ≤ 1 ∧
      y = x + (a • u + b • v) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,0,by decide,by decide,by decide,by simp⟩
  · exact ⟨-1,0,by decide,by decide,by decide,by simp [sub_eq_add_neg]⟩
  · exact ⟨0,1,by decide,by decide,by decide,by simp⟩
  · exact ⟨0,-1,by decide,by decide,by decide,by simp [sub_eq_add_neg]⟩
  · exact ⟨1,-1,by decide,by decide,by decide,by simp [sub_eq_add_neg,add_assoc]⟩
  · exact ⟨-1,1,by decide,by decide,by decide,by simp [sub_eq_add_neg,add_assoc,add_comm v]⟩

theorem Within.lift (h : Within u v x r y) :
    ∃ a b : ℤ, a.natAbs ≤ r ∧ b.natAbs ≤ r ∧ (a+b).natAbs ≤ r ∧
      y = x + (a • u + b • v) := by
  induction h with
  | here => exact ⟨0,0,by simp,by simp,by simp,by simp⟩
  | step _ e ih =>
    obtain ⟨a,b,ha,hb,hc,eq⟩ := ih
    obtain ⟨i,j,hi,hj,hk,z⟩ := e.lift
    refine ⟨a+i,b+j,by omega,by omega,by omega,?_⟩
    rw [z,eq,add_smul,add_smul,add_add_add_comm (a • u) (i • u),add_assoc]

end Kagome.Color
