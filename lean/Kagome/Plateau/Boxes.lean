import Kagome.Plateau.Squeeze

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Periodic hosts for arbitrary open rectangles. Enlarge each side to
the next strictly larger multiple of three, leaving at least one empty seam. -/
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T)

def Spans : Prop := ∀ x : T, ∃ i j : ℤ, x = i • u + j • v

def Long (L : ℕ) : Prop :=
  ∀ i j : ℤ, i • u + j • v = 0 → i ≠ 0 ∨ j ≠ 0 →
    L ≤ max (max i.natAbs j.natAbs) (i+j).natAbs

def Uniform (L : ℕ) (c : ℝ) : Prop :=
  ∀ (T : Type) [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T),
    Spans u v → Long u v L →
    ∀ χ : T →+ Color3, χ u = 1 → χ v = -1 → Floor u v c

def pad (x : ℕ) := 3*(x/3+1)

theorem larger (x : ℕ) : x < pad x ∧ pad x ≤ x+3 := by unfold pad; omega

theorem padding {x : ℕ} : 3 ∣ pad x := dvd_mul_right _ _

abbrev Rect (m n : ℕ) := ZMod m × ZMod n
def right (m n : ℕ) : Rect m n := (1,0)
def above (m n : ℕ) : Rect m n := (0,1)

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem generated_box (m n : ℕ) [NeZero m] [NeZero n] :
    Spans (right m n) (above m n) := by
  rintro ⟨x,y⟩
  refine ⟨x.val,y.val,?_⟩
  ext <;> simp [right,above,zsmul_eq_mul]

omit [NeZero m] [NeZero n] in
theorem periods_box {L : ℕ} (a : L ≤ m) (b : L ≤ n) :
    Long (right m n) (above m n) L := by
  intro i j eq ne
  have di : (m:ℤ) ∣ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [right,above,zsmul_eq_mul] using congrArg Prod.fst eq
  have dj : (n:ℤ) ∣ j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [right,above,zsmul_eq_mul] using congrArg Prod.snd eq
  rcases ne with h|h
  · have := Int.natAbs_le_of_dvd_ne_zero di h; omega
  · have := Int.natAbs_le_of_dvd_ne_zero dj h; omega

noncomputable def boxPaint (dm : 3 ∣ m) (dn : 3 ∣ n) : Rect m n →+ Color3 where
  toFun x := ZMod.castHom dm (ZMod 3) x.1 - ZMod.castHom dn (ZMod 3) x.2
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,map_add]; abel

omit [NeZero m] [NeZero n] in
theorem box_colors (dm : 3 ∣ m) (dn : 3 ∣ n) :
    boxPaint dm dn (right m n) = 1 ∧ boxPaint dm dn (above m n) = -1 := by
  simp only [boxPaint,right,above,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_one,map_zero,sub_zero,zero_sub,and_self]

def indices (m x : ℕ) := (range x).image (fun i : ℕ => (i : ZMod m))
def rectangle (m n x y : ℕ) : Finset (Rect m n) := indices m x ×ˢ indices n y

def sample (m n x y : ℕ) : Finset (Spins (Rect m n)) :=
  let B := rectangle m n x y
  B.disjSum (B.disjSum B)

omit [NeZero m] in
theorem index_card {x : ℕ} (a : x < m) : (indices m x).card = x := by
  have inj : Set.InjOn (fun i : ℕ => (i : ZMod m)) ↑(range x) := by
    intro i hi j hj eq
    have i' := (mem_range.mp hi).trans a
    have j' := (mem_range.mp hj).trans a
    have h := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt i',Nat.mod_eq_of_lt j'] using h
  rw [indices,card_image_iff.mpr inj,card_range]

omit [NeZero m] [NeZero n] in
theorem sample_card {x y : ℕ} (a : x < m) (b : y < n) :
    (sample m n x y).card = 3*x*y := by
  simp only [sample,card_disjSum,rectangle,card_product,index_card a,index_card b]
  ring

theorem site_total (m n : ℕ) [NeZero m] [NeZero n] :
    Fintype.card (Spins (Rect m n)) = 3*m*n := by
  simp only [Spins,Rect,Fintype.card_sum,Fintype.card_prod,ZMod.card]
  ring

end Kagome.Plateau
