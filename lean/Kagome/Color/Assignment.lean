import Kagome.Color.Balance
import Kagome.Color.Events

/-! Give a flip to the endpoint of its anchor's selected color when
possible. The oriented source is the fixed fallback. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] {u v : T}
  (p : Paint u v) (c : T → Hue) (w : Finset (Site T))

def assign (e : Site T) : T :=
  if p.hue ((torus u v).dst e) = c (up e) then (torus u v).dst e else (torus u v).src e

theorem assign_end (e : Site T) : Touch u v e (assign p c e) := by
  unfold assign Touch
  split <;> simp

theorem assign_hue {e : Site T} (h : HasColor p e (c (up e))) :
    p.hue (assign p c e) = c (up e) := by
  unfold assign
  split
  · assumption
  · exact h.resolve_right ‹_›

theorem assign_forced {e : Site T} {x : T} (t : Touch u v e x)
    (h : p.hue x = c (up e)) : assign p c e = x := by
  have ok : HasColor p e (c (up e)) := (has_iff _ _ _).mpr ⟨_,t,h⟩
  exact unique_end p (assign_end _ _ _) t ((assign_hue p c ok).trans h.symm)

noncomputable def delivery := assign p (chosen p w)

variable [DecidableEq T]

/-- Signed integer quantity at the two physical faces with anchor x. -/
noncomputable def signed (x : T) : ℤ := deficit u v w (delivery p w) x

theorem unit_face {x : T} {a : Hue} (b : Bool) (localPass : PassBall p w a x 2)
    (constant : ∀ y, Within u v x 2 y → c y = a) :
    load u v w (assign p c) (x,b) = 1 := by
  obtain ⟨z,⟨hz,hue⟩,uniq⟩ := rainbow p (x,b) a
  obtain ⟨e,⟨he,te⟩,only⟩ := (localPass z (corner_close hz)).1 hue
  have same := constant _ (sender_close hz te)
  have hit := assign_forced p c te (hue.trans same.symm)
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext d
  rw [senders,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hd,hm⟩
    have dist := sender_close hm (assign_end p c d)
    have t := (localPass _ dist).2 d hd rfl
    have same' := constant _ dist
    have color := assign_hue p c (e := d) (by rwa [same'])
    have eq := uniq _ ⟨hm,color.trans same'⟩
    exact only d ⟨hd,eq ▸ assign_end p c d⟩
  · rintro rfl
    exact ⟨he,hit.symm ▸ hz⟩

theorem signed_clear (τ : ℕ) (x : T)
    (h : ∀ y, Within u v x 2 y → ¬ Defect p w τ y) : signed p w x = 0 := by
  have eq := unit_face p (chosen p w) w (x := x) (a := chosen p w x)
  have f := clean_ball p w τ x h
  have k := clean_constant p w τ x h
  rw [signed,delivery,deficit,eq false f k,eq true f k]
  norm_num

theorem signed_witness (τ : ℕ) (x : T) (nz : signed p w x ≠ 0) :
    ∃ y, Within u v x 2 y ∧ Defect p w τ y := by
  by_contra! bad
  exact nz (signed_clear p w τ x bad)

theorem signed_bound (x : T) : |signed p w x| ≤ 34 := by
  have h := deficit_bounds w (delivery p w) p (assign_end _ _) x
  rw [signed,abs_le]
  omega

variable [Fintype T]

theorem signed_balance : (∑ x, signed p w x) = 6 * ((packing T : ℤ) - w.card) :=
  balance w _ p

theorem signed_real : (∑ x, (signed p w x : ℝ)) = 6 * ((packing T : ℝ) - w.card) :=
  balance_real w _ p

theorem one_extra (h : w.card = packing T + 1) : (∑ x, signed p w x) = -6 := by
  rw [signed_balance,h]
  omega

theorem compatible_signed (g : Generated u v) (h : Compatible u v) :
    (∑ x, signed (paint g h) w x) = 6 * (((Fintype.card T / 3 : ℕ) : ℤ) - w.card) :=
  signed_balance _ _

theorem global_size {a : Hue} (h : Global p w a) : w.card = packing T := by
  have unit (x : T) (b : Bool) : load u v w (assign p (fun _ => a)) (x,b) = 1 :=
    unit_face p _ w b (fun y _ => h y) (fun _ _ => rfl)
  have zero (x : T) : deficit u v w (assign p (fun _ => a)) x = 0 := by
    rw [deficit,unit,unit]
    norm_num
  have eq := balance w (assign p (fun _ => a)) p
  simp only [zero,sum_const_zero] at eq
  omega

end Kagome.Color
