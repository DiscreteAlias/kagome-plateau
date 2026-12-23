import Kagome.Quantum.Annuli

/-! Inject the earlier active scales into changed triangles. Thus the physical
row can pay the weight of the current word with its scale discount. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Triangle

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} {p : Paint u v} {y : T} {a b : Hue} {t r : ℕ}
  (g : Root p y t r a b)
  (i : Fin (nfree g)) (c : Word (nfree g))

theorem rank_le {j : ℕ} (ht : t = scale j) :
    (past (Alert p a (anchor g i) (rest g c i)) j).card ≤ changes c := by
  let A := Alert p a (anchor g i) (rest g c i)
  have pick (k : ↥(past A j)) :
      ∃ h, c h ≠ 0 ∧ Band u v (anchor g i) k.val (anchor g h) := by
    obtain ⟨lt,active,m⟩ := (past_iff A _ _).mp k.property
    exact earlier_change g i c ht lt m active
  choose f hf using pick
  let B := univ.filter (fun h => c h ≠ 0)
  let F : ↥(past A j) → ↥B := fun k => ⟨f k,mem_filter.mpr ⟨mem_univ _,(hf k).1⟩⟩
  have inj : Function.Injective F := by
    intro k l eq
    have e : f k = f l := congrArg Subtype.val eq
    have x := (hf k).2
    rw [e] at x
    have mk := ((past_iff A _ _).mp k.property).2.2
    have ml := ((past_iff A _ _).mp l.property).2.2
    rcases lt_trichotomy k.val l.val with lt|same|gt
    · exact (separate lt (mk.trans ml.symm) x (hf l).2).elim
    · exact Subtype.ext same
    · exact (separate gt (ml.trans mk.symm) (hf l).2 x).elim
  have bound := Fintype.card_le_of_injective F inj
  rw [Fintype.card_coe,Fintype.card_coe] at bound
  refine bound.trans_eq ?_
  unfold B
  rw [card_filter,changes]
  exact sum_congr rfl fun k _ => by by_cases h : c k = 0 <;> simp [h,bit]

theorem regular_paid {j : ℕ} (ht : t = scale j) (hr : r = 2*t) :
    Triangle.weight c ≤ ticket (Alert p a (anchor g i) (rest g c i)) j := by
  unfold ticket
  rw [if_pos (current_alert g i c ht hr)]
  unfold Triangle.weight decay
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) (rank_le g i c ht))

theorem extra_paid {n : ℕ} (w : Word n) : Triangle.weight w ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

end Kagome.Quantum
