import Kagome.Quantum.Account

/-! Every switch is detected at some dyadic scale. Bound the two contributions
to the original observable separately to preserve their multiplicities. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Color.Bulk
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} (p : Paint u v) (ψ : State (Site T))

def ScaleCover (n : ℕ) : Prop :=
  ∀ (w : Finset (Site T)) (y : T), Switch p w tau y →
    ∃ j ∈ range n, Ambiguous p w y (scale j) (2*scale j)

/- Only a finite cutoff is needed. It may depend on the torus but
none of the constants in the estimates depend on that cutoff. -/
omit [DecidableEq T] in
theorem cutoff (gen : Generated u v) : ∃ n, ScaleCover p n := by
  classical
  have ex (w : Finset (Site T)) (y : T) : ∃ j, Switch p w tau y →
      Ambiguous p w y (scale j) (2*scale j) := by
    by_cases h : Switch p w tau y
    · obtain ⟨j,hj⟩ := dyadic_switch p w tau y gen (by decide) h
      have eq : scale j = 2^j * tau := by rw [scale,add_comm,pow_add]; rfl
      rw [pow_succ',mul_assoc,← eq] at hj
      exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun f => (h f).elim⟩
  choose J hJ using ex
  refine ⟨(∑ w, ∑ y, J w y) + 1,fun w y h => ⟨J w y,mem_range.mpr ?_,hJ w y h⟩⟩
  exact Nat.lt_succ_of_le ((single_le_sum (f:=J w) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
    (single_le_sum (f:=fun z => ∑ x, J z x) (fun _ _ => Nat.zero_le _) (mem_univ w)))

noncomputable def pairHits (j r : ℕ) (w : Finset (Site T)) (y : T) :=
  ∑ a, ∑ b, flag (targets p y (scale j) r a b) w

theorem hits_pos (j r : ℕ) (w : Finset (Site T)) (y : T) : 0 ≤ pairHits p j r w y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (flag_bounds _ _).1

theorem hit_ambiguous {j r : ℕ} (w : Finset (Site T)) (y : T)
    (wide : scale j/4 ≤ r) (h : Ambiguous p w y (scale j) r) :
    1 ≤ pairHits p j r w y := by
  obtain ⟨bad,a,b,ne,left,right⟩ := h
  have target : w ∈ targets p y (scale j) r a b :=
    (mem_marked (Meets p y (scale j) r a b) w).mpr
      ⟨by have := scale_min j; omega,wide,bad,ne,left,right⟩
  unfold pairHits
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg (fun _ _ =>
    (flag_bounds _ _).1)) (mem_univ a))
  refine le_trans ?_ (single_le_sum (fun _ _ => (flag_bounds _ _).1) (mem_univ b))
  rw [flag,if_pos target]

theorem hits_cover {n : ℕ} (hn : ScaleCover p n) (w : Finset (Site T)) (y : T) :
    Z p w y ≤ pairHits p 0 (3*radius) w y +
      ∑ j ∈ range n, pairHits p j (2*scale j) w y := by
  rw [Z,add_comm]
  apply add_le_add
  · unfold flag
    split
    · rename_i h
      exact hit_ambiguous p w y (by decide) ((mem_marked
        (fun x => Ambiguous p w x tau (3*radius)) y).mp h)
    exact hits_pos _ _ _ _ _
  · unfold flag
    split
    · rename_i h
      obtain ⟨j,hj,amb⟩ := hn w y ((mem_marked _ _).mp h)
      have wide : scale j / 4 ≤ 2 * scale j := by omega
      exact (hit_ambiguous p w y wide amb).trans (single_le_sum
        (f := fun k => pairHits p k (2*scale k) w y) (fun k _ => hits_pos p k (2*scale k) w y) hj)
    exact sum_nonneg fun k _ => hits_pos p k (2*scale k) w y

end Kagome.Quantum
