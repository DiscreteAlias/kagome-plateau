import Kagome.Cover.Tracks

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

variable {T : Type} [AddCommGroup T] {u v : T}

/-- Three spin species. Direction records the offset up minus down. -/
abbrev Dir := Fin 3

def dir : Site T → Dir
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def shift (u v : T) (d : Dir) := if d = 0 then v else if d = 1 then u else 0

def spinAt (x : T) (d : Dir) := if d = 0 then horizontal x else
  if d = 1 then vertical x else diagonal x

def du (d : Dir) : ℤ := if d = 1 then 1 else 0
def dv (d : Dir) : ℤ := if d = 0 then 1 else 0

theorem parts (a : Dir) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide

theorem shift_lift (a : Dir) : shift u v a = du a • u + dv a • v := by
  rcases parts a with rfl|rfl|rfl <;> simp [shift,du,dv]

omit [AddCommGroup T] in
theorem recover (e : Site T) : spinAt (up e) (dir e) = e := by
  rcases e with x|x|x <;> rfl

theorem down_eq (e : Site T) : down u v e = up e - shift u v (dir e) := by
  rcases e with x|x|x <;> simp [up,down,shift,dir]

theorem anchor_dist (e : Site T) : Within u v (up e) 1 (down u v e) := by
  rcases e with x|x|x
  · exact Adj.one (.inr (.inr (.inr (.inl rfl))))
  · exact Adj.one (.inr (.inl rfl))
  · exact .here _

variable {a b c d e f : Site T}

omit [AddCommGroup T] in
theorem up_ne (hab : a ≠ b) (same : up a = up b) : dir a ≠ dir b := by
  intro h
  exact hab ((recover a).symm.trans (by rw [same,h,recover]))

theorem down_ne (hab : a ≠ b) (same : down u v a = down u v b) : dir a ≠ dir b := by
  intro h
  rw [down_eq,down_eq,h] at same
  exact up_ne hab (sub_left_injective same) h

theorem code_bound (a : Dir) : 0 ≤ du a ∧ 0 ≤ dv a ∧ du a + dv a ≤ 1 := by
  rcases parts a with rfl|rfl|rfl <;> decide

theorem same_sums (sys : SystoleAtLeast u v 4) (i j k l m n : Dir)
    (eq : shift u v i + shift u v j + shift u v k =
      shift u v l + shift u v m + shift u v n) :
    du i + du j + du k = du l + du m + du n ∧ dv i + dv j + dv k = dv l + dv m + dv n := by
  simp only [shift_lift] at eq
  have rel : ((du i+du j+du k)-(du l+du m+du n)) • u +
      ((dv i+dv j+dv k)-(dv l+dv m+dv n)) • v = 0 := by
    simp only [sub_smul,add_smul]
    rw [← sub_eq_zero] at eq
    exact (by convert eq using 1; abel)
  have r := sys _ _ rel
  have := code_bound i
  have := code_bound j
  have := code_bound k
  have := code_bound l
  have := code_bound m
  have := code_bound n
  omega

theorem no_four : ∀ a b c d : Dir, a ≠ b → b ≠ c → c ≠ d →
    du a + du c = du b + du d → dv a + dv c = dv b + dv d → False := by decide

set_option maxHeartbeats 2000000 in
theorem six_word : ∀ a b c d e f : Dir, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ f →
    du a + du c + du e = du b + du d + du f →
    dv a + dv c + dv e = dv b + dv d + dv f →
    a = d ∧ b = e ∧ c = f ∧ a ≠ c := by decide

end Kagome.Cover
