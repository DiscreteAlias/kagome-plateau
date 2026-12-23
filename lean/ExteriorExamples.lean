import Kagome

/-! Symbolic client. Take any sufficiently large side divisible by three.
Construct a normalized (q+1)-flip state and use the
operator inequality at that size. The estimate itself works for every
normalized vector in the sector, as the general example checks. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
open Finset Kagome.Color Kagome.Color.Bulk Kagome.Quantum
open Kagome.Projection.Periodic Kagome.Spin Kagome.Guide

-- Restate (Q) as two sums of cardinals and the shifted Hamiltonian at J=1.
-- This client uses no systole, sector or unit-norm premise.
example {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {u v : T}
    (p : Paint u v) (gen : Generated u v) (ψ : Finset (Site T) → ℂ) :
    let f := ∑ w, Complex.normSq (ψ w) * ((failures p w (2^20)).card : ℝ)
    let z := ∑ w, Complex.normSq (ψ w) *
      (((switches p w (2^20)).card : ℝ) + (ambiguities p w (2^20) (2^100)).card)
    z ≤ (f + z) / 2^100 + 2^18 *
      (bra ψ (uniformH (torus u v) 1 ψ - (pol (Face T) 1 : ℂ) • ψ)).re := by
  have hf (w : Finset (Site T)) : (∑ y, F p w y) = ((failures p w tau).card : ℝ) := by
    simp [F,flag]
  have h := physical_Q p ψ gen
  unfold Kagome.Cover.Qbound meanCount at h
  simp_rw [hf,Z_count] at h
  rw [torus_shift,one_mul]
  exact h

example (threshold : ℕ) : ∃ n, threshold ≤ n ∧ 100*radius ≤ n ∧ 3 ∣ n := by
  exact ⟨3*(threshold+34*radius),by omega,by omega,dvd_mul_right _ _⟩

private abbrev G (n : ℕ) := ZMod n × ZMod n
private def u (n : ℕ) : G n := (1,0)
private def v (n : ℕ) : G n := (0,1)

variable (n : ℕ) [NeZero n]

private theorem generators : Generated (u n) (v n) := by
  rintro ⟨a,b⟩
  refine ⟨a.val,b.val,?_⟩
  ext <;> simp [u,v,zsmul_eq_mul]

omit [NeZero n] in
private theorem divides {a b : ℤ} (eq : a • u n + b • v n = 0) :
    (n : ℤ) ∣ a ∧ (n : ℤ) ∣ b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨by simpa [u,v,zsmul_eq_mul] using congrArg Prod.fst eq,
    by simpa [u,v,zsmul_eq_mul] using congrArg Prod.snd eq⟩

variable (d3 : 3 ∣ n) (size : 100*radius ≤ n)

omit [NeZero n] in
include d3 in
private theorem compatible_periods : Compatible (u n) (v n) := by
  intro a b eq
  obtain ⟨da,db⟩ := divides n eq
  have d : (3 : ℤ) ∣ n := by exact_mod_cast d3
  exact dvd_sub (d.trans da) (d.trans db)

omit [NeZero n] in
private theorem long_periods : SystoleAtLeast (u n) (v n) (n) := by
  intro a b eq nz
  obtain ⟨da,db⟩ := divides n eq
  have le : n ≤ (n : ℤ).natAbs := by omega
  rcases nz with h|h
  · have := Int.natAbs_le_of_dvd_ne_zero da h
    omega
  · have := Int.natAbs_le_of_dvd_ne_zero db h
    omega

omit [NeZero n] in
include size in
private theorem bulk_size : SystoleAtLeast (u n) (v n) (100*radius) :=
  fun _ _ e h => size.trans (long_periods n _ _ e h)

include d3 size

example (ψ : State (Site (G n))) (hk : Sector (packing (G n)+1) ψ)
    (unit : mass ψ = 1) {J : ℝ} (hJ : 0 < J) :
    0 < J * rate Kagome.Cover.gamma ∧ J * rate Kagome.Cover.gamma ≤
      (bra ψ (uniformH (torus (u n) (v n)) J ψ - (pol (Face (G n)) J : ℂ) • ψ)).re :=
  extra_energy (generators n) (compatible_periods n d3) (bulk_size n size) ψ hk unit hJ

example : ∃ ψ : State (Site (G n)), Sector (packing (G n)+1) ψ ∧ mass ψ = 1 ∧
    ∀ J : ℝ, 0 < J → 0 < J * rate Kagome.Cover.gamma ∧ J * rate Kagome.Cover.gamma ≤
      (bra ψ (uniformH (torus (u n) (v n)) J ψ - (pol (Face (G n)) J : ℂ) • ψ)).re := by
  let p := paint (generators n) (compatible_periods n d3)
  let w := insert (vertical 0) ((fiber p 0).image horizontal)
  have card : w.card = packing (G n) + 1 := by
    have inj : Function.Injective (horizontal (T := G n)) := by
      intro x y eq
      exact Sum.inl.inj eq
    have off : vertical 0 ∉ (fiber p 0).image horizontal := by simp [horizontal,vertical]
    unfold w
    rw [card_insert_of_notMem off,card_image_of_injective _ inj,fiber_size]
  have hk : Sector (packing (G n)+1) (ket w) := by
    intro t ne
    have diff : t ≠ w := fun h => ne ((congrArg Finset.card h).trans card)
    exact if_neg diff
  exact ⟨ket w,hk,ket_mass w,fun _ hJ => extra_energy (generators n) (compatible_periods n d3)
    (bulk_size n size) _ hk (ket_mass w) hJ⟩
