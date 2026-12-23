import Kagome.Color.Stars

/-! The signed deficit before imposing a color policy. The exact global
sum is independent of every decision about where to send an occupied spin. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] [DecidableEq T]
  (u v : T) (w : Finset (Site T)) (dest : Site T → T)

def senders (f : Face T) : Finset (Site T) :=
  w.filter (fun e => dest e ∈ corners u v f)

def load (f : Face T) : ℕ := (senders u v w dest f).card

def deficit (x : T) : ℤ :=
  2 - (load u v w dest (x,false) : ℤ) - load u v w dest (x,true)

theorem load_sum (f : Face T) :
    load u v w dest f = ∑ e ∈ w, if f ∈ around u v (dest e) then 1 else 0 := by
  simp only [load,senders,mem_around,sum_boole,Nat.cast_id]

variable {u v} (p : Paint u v)

include p in
theorem load_cap (ends : ∀ e, Touch u v e (dest e)) (f : Face T) :
    load u v w dest f ≤ 18 := by
  have sub : senders u v w dest f ⊆ (corners u v f).biUnion (starAt u v) := by
    intro e he
    exact mem_biUnion.mpr ⟨dest e,(mem_filter.mp he).2,(mem_star _ _ _ _).mpr (ends e)⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simp_rw [star_size p]
  rw [sum_const,corners_size p]
  decide

include p in
theorem deficit_bounds (ends : ∀ e, Touch u v e (dest e)) (x : T) :
    -34 ≤ deficit u v w dest x ∧ deficit u v w dest x ≤ 2 := by
  unfold deficit
  have h := load_cap w dest p ends (x,false)
  have k := load_cap w dest p ends (x,true)
  omega

variable [Fintype T]

/-- For the unrestricted identity even non-endpoint targets work. -/
theorem total_load_formula :
    (∑ f, load u v w dest f) = ∑ e ∈ w, (around u v (dest e)).card := by
  simp_rw [load_sum]
  rw [sum_comm]
  simp

include p in
theorem total_load : (∑ f, load u v w dest f) = 6 * w.card := by
  rw [total_load_formula]
  simp_rw [around_size p]
  rw [sum_const,smul_eq_mul,mul_comm]

include p in
theorem balance_raw :
    (∑ x, deficit u v w dest x) = 2 * (Fintype.card T : ℤ) - 6 * w.card := by
  have sum : (∑ f, (load u v w dest f : ℤ)) = 6 * w.card := by
    exact_mod_cast total_load w dest p
  rw [Fintype.sum_prod_type] at sum
  simp only [Fintype.sum_bool,sum_add_distrib] at sum
  simp only [deficit,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  omega

include p in
theorem balance :
    (∑ x, deficit u v w dest x) = 6 * ((packing T : ℤ) - w.card) := by
  rw [balance_raw w dest p,centers p]
  push_cast
  ring

include p in
theorem balance_real :
    (∑ x, (deficit u v w dest x : ℝ)) = 6 * ((packing T : ℝ) - w.card) := by
  exact_mod_cast balance w dest p

omit [DecidableEq T] in
theorem compatible_balance (g : Generated u v) (hc : Compatible u v) [DecidableEq T] :
    (∑ x, deficit u v w dest x) = 6 * ((packing T : ℤ) - w.card) :=
  balance w dest (paint g hc)

end Kagome.Color
