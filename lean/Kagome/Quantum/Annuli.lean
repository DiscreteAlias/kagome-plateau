import Kagome.Quantum.Exterior
import Kagome.Quantum.Rank
import Kagome.Color.Scales

/-! Locate failed tests on the erased word. Earlier active scales of the same
residue force changes on pairwise disjoint sets of up triangles. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Triangle

def scale (j : ℕ) := 2^(20+j)

theorem scale_min (j : ℕ) : 1048576 ≤ scale j :=
  pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.le_add_right 20 j)

theorem scale_gap {i j : ℕ} (lt : i < j) (m : i % 4 = j % 4) :
    16*scale i ≤ scale j := by
  rw [scale,scale,show 16 = 2^4 by decide,← pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)

variable {T : Type} [AddCommGroup T]
  {u v : T} {p : Paint u v} {y : T} {a b : Hue} {t r : ℕ}

/-- A scale is charged only if the exterior itself witnesses a failed
test in this annulus. The predicate is independent of the center y. -/
def Alert (p : Paint u v) (a : Hue) (z : T) (s : Finset (Site T)) (j : ℕ) :=
  ∃ d, Within u v z (3*scale j) d ∧ ¬Within u v z (scale j/4) d ∧ ¬Pass p s a d

def Band (u v z : T) (j : ℕ) (d : T) :=
  Within u v z (3*scale j + 1) d ∧ ¬Within u v z (scale j/4 - 1) d

theorem separate {i j : ℕ} {z d : T} (lt : i < j) (m : i%4 = j%4)
    (hi : Band u v z i d) (hj : Band u v z j d) : False :=
  hj.2 (hi.1.mono (by have := scale_gap lt m; have := scale_min i; omega))

variable [Fintype T] [DecidableEq T] (g : Root p y t r a b)
  (i : Fin (nfree g)) (c : Word (nfree g))

theorem current_alert {j : ℕ} (ht : t = scale j) (hr : r = 2*t) :
    Alert p a (anchor g i) (rest g c i) j := by
  have h := meets g
  have big := h.large
  have near := (old_spec g i).2.2
  obtain ⟨d,far,miss⟩ := (failed_iff p g.val y r).mp h.bad a
  have remote : ¬ Within u v y (t/2) d := fun s => miss (h.left d s)
  have same (e : Site T) (close : Within u v d 1 (up e)) :
      e ∈ g.val ↔ e ∈ rest g c i :=
    rest_outside g i c e fun eq => remote ((eq.append close.symm).mono (by omega))
  refine ⟨d,(near.symm.append far).mono (by omega),?_,fun f =>
    miss ((pass_local p g.val a d same).mpr f)⟩
  exact fun e => remote ((near.append e).mono (by omega))

theorem earlier_change {j k : ℕ} (ht : t = scale j) (lt : k < j)
    (m : k%4 = j%4) (active : Alert p a (anchor g i) (rest g c i) k) :
    ∃ h, c h ≠ 0 ∧ Band u v (anchor g i) k (anchor g h) := by
  obtain ⟨d,close,far,bad⟩ := active
  have gap := scale_gap lt m
  have life := scale_min k
  have near := (old_spec g i).2.2
  have pass := (meets g).left d ((near.append close).mono (by omega))
  by_contra! deny
  apply bad
  apply (pass_local p g.val a d ?_).mp pass
  intro e de
  apply rest_local g i c
  · intro eq
    apply far
    rw [eq] at de
    exact de.symm.mono (by omega)
  · intro h eq
    rw [← eq] at de
    by_contra nz
    exact deny h nz ⟨close.append de,fun small =>
      far ((small.append de.symm).mono (by omega))⟩

end Kagome.Quantum
