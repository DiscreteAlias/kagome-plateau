import Kagome.Bridge
import Mathlib.Algebra.Group.Fin.Basic

/-!
Controls for the formal interface. The first is a synthetic witness with
a one-word basis, no ambiguous events and every patch forbidden. It only
shows consistency of the abstract hypotheses for k = q + 1. The second
uses M = 3q to test a deliberately weakened scalar premise.
-/

set_option autoImplicit false

namespace Kagome.Controls

open Guide

abbrev Sites := Fin (9 * 2^40)

noncomputable def badWord (q : ℕ) : PatchData Sites q (q+1) where
  F := fun _ => 0
  Z := fun _ => 0
  I := fun _ => 1
  d := fun _ => -6 / (9 * 2^40)
  H := fun _ _ => 0
  inner := Finset.univ
  outer := Finset.univ
  ball := fun _ => Finset.univ
  hF := fun _ => le_rfl
  hZ := fun _ => le_rfl
  hI := fun _ => zero_le_one
  hH := fun _ _ => le_rfl
  balance := by
    simp only [Finset.sum_const, Finset.card_univ, Sites, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  inner_min := by norm_num [Sites]
  outer_max := by norm_num [Sites]
  vpos := by intros; norm_num [Sites]
  vinner := by intros; norm_num [Sites]
  vouter := by intros; norm_num [Sites]
  last := by intros; simp [window]
  localBound := by
    intros
    norm_num [window, Sites, nsmul_eq_mul]

noncomputable def toy (q : ℕ) : Model Unit Sites Unit Empty 1 q (q+1) (9 * 2^40) where
  ψ := fun _ => 1
  normalized := by simp
  data := fun _ => badWord q
  spectral := {
    g := 9 * 2^40
    L := 9 * 2^40
    projection := fun _ _ => 0
    occurrences := fun _ _ => 1
    faceEnergy := fun _ => 9 * 2^40
    gap_pos := by norm_num
    ratio := by simp
    energy := by simp
    positive := by intros; norm_num
    nonnegative := fun _ _ => zero_le_one
    overlap := by intros; norm_num [Sites]
    bounded := fun _ _ => le_rfl
    vanishes := fun _ _ _ => rfl
    residual := by intros; simp }
  groups := {
    size := fun _ => 0
    level := fun _ => 0
    large := fun g => nomatch g
    embed := fun g => nomatch g }
  cover := by intros; simp [badWord, Triangle.Groups.hits]
  leakage := by intros; simp [badWord, Triangle.Groups.leak]
  budget := by norm_num [Triangle.Groups.spent]

/-- A real witness of the abstract input type, with |T| = 3q. -/
theorem inhabited :
    Nonempty (Model Unit Sites Unit Empty 1 (3 * 2^40) (3 * 2^40 + 1) (9 * 2^40)) :=
  ⟨toy _⟩

/-- The mistaken volume term permits E = 0 at k = q+1, even with M = 3q. -/
theorem volumeAtSize (q : ℕ) (hq : 2^100 ≤ 3 * (q : ℝ)) :
    ∃ (f z ι E : ℝ), 0 ≤ f ∧ 0 ≤ z ∧ 0 ≤ ι ∧ 0 ≤ E ∧
      ι ≤ 1 * E ∧ z ≤ (3 * q : ℝ) / 2^100 + 2^18 * E ∧
      f / 2^52 - 2^21 * z - 2^11 * ι ≤ 6 * ((q : ℝ) - ((q + 1 : ℕ) : ℝ)) ∧
      E = 0 ∧ E < rate 1 := by
  refine ⟨0, 1, 0, 0, ?_⟩
  norm_num [rate]
  linarith only [hq]

end Kagome.Controls
