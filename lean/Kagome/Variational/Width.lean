import Kagome.Variational.Positive
import Kagome.Variational.Tile

/-! The physical width uses the minimum on the whole space, and for bulk
agreement the limit along every L = 3(n+3). The even sides suffice to
exclude an offset, since every subsequence would have to agree. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset Filter Topology
open Plateau (Spins form)

variable {E : Type} [Fintype E]

noncomputable def bottom (A : Op E) : ℝ :=
  sSup {a : ℝ | ∀ p, a * mass p ≤ form A p}

theorem bottom_minimum {A : Op E} {p : State E} (h : Plateau.Ground A p) :
    bottom A = form A p := by
  apply IsGreatest.csSup_eq
  constructor
  · intro r
    by_cases z : r = 0
    · simp [z,form,mass]
    have a := h.2 _ (Plateau.normalized z)
    rw [Plateau.form_scale,Plateau.factor_size z,inv_mul_eq_div,le_div_iff₀ (Plateau.size_pos z)] at a
    exact a
  · intro t a
    have n : mass p = 1 := h.1
    simpa only [n,mul_one] using a p

theorem bottom_le (A : Op E) (p : State E) (n : mass p = 1) : bottom A ≤ form A p := by
  obtain ⟨r,g⟩ := Plateau.ground_exists A
  rw [bottom_minimum g]
  exact g.2 p n

variable {T : Type} [AddCommGroup T] [DecidableEq T] [Fintype T]
  {u v : T} {Δ ε : ℝ} {X : Finset (Spins T)} {m : ℕ}

noncomputable def line (T : Type) [Fintype T] (Δ μ : ℝ) : ℝ :=
  polarized T Δ (1+2*Δ-μ) - μ * (Fintype.card (Spins T) / 9 : ℕ)

theorem trial_energy (μ : ℝ) {p : State (Spins T)}
    (n : mass p = 1) (s : Sector (Fintype.card (Spins T) / 9 + m) p)
    (c : cost u v Δ (1+2*Δ) p = m*ε) :
    form (xxz u v Δ (1+2*Δ-μ)) p - line T Δ μ = m * (ε-μ) := by
  rw [xxz_form,cost_shift _ _ _ _ _ s,c,n,line,Nat.cast_add]
  ring

theorem variational (μ : ℝ)
    (a : Attains u v Δ X (Fintype.card (Spins T) / 9 + m) (m*ε)) :
    bottom (xxz u v Δ (1+2*Δ-μ)) - line T Δ μ ≤ m * (ε-μ) := by
  obtain ⟨p,_,n,s,c⟩ := a
  exact (sub_le_sub_right (bottom_le _ p n) _).trans_eq (trial_energy μ n s c)

theorem at_zero (u v : T) (h : -(1/2) ≤ Δ) :
    bottom (xxz u v Δ (1+2*Δ-0)) = line T Δ 0 := by
  rw [line,zero_mul,sub_zero,sub_zero]
  obtain ⟨p,g⟩ := Plateau.ground_exists (xxz u v Δ (1+2*Δ))
  apply le_antisymm
  · have b := bottom_le (xxz u v Δ (1+2*Δ)) (ket ∅) (ket_mass _)
    rw [xxz_form,vacuum_cost,ket_mass,mul_one,zero_add] at b
    exact b
  · rw [bottom_minimum g,xxz_form,show mass p = 1 from g.1,mul_one]
    exact le_add_of_nonneg_left (saturation_pos _ _ h p)

def side (n : ℕ) := 3 * (n+3)
instance side_nonzero (n : ℕ) : NeZero (side n) := ⟨by unfold side; omega⟩
theorem side_big (n : ℕ) : 4 ≤ side n := by unfold side; omega
theorem side_three (n : ℕ) : 3 ∣ side n := dvd_mul_right _ _

noncomputable def volume (n : ℕ) := Fintype.card (Spins (Sq (side n)))
noncomputable def difference (n : ℕ) (Δ μ : ℝ) :=
  bottom (xxz (ex (side n)) (ey (side n)) Δ (1+2*Δ-μ)) - line (Sq (side n)) Δ μ

noncomputable def finiteWidth (n : ℕ) (Δ : ℝ) :=
  sSup {μ : ℝ | 0 ≤ μ ∧ difference n Δ μ = 0}

def agreement (Δ : ℝ) := {μ : ℝ | 0 ≤ μ ∧
  Tendsto (fun n => difference n Δ μ / volume n) atTop (𝓝 0)}

noncomputable def bulkWidth (Δ : ℝ) := sSup (agreement Δ)

theorem spin_volume (n : ℕ) : volume n = 3 * (side n)^2 := by
  simp only [volume,Spins,Sq,Fintype.card_sum,Fintype.card_prod,ZMod.card]
  ring

theorem finite_bound (n : ℕ) (h : -(1/2) ≤ Δ)
    (trial : Attains (ex (side n)) (ey (side n)) Δ (block (ex (side n)) (ey (side n)) 0) 5 ε) :
    finiteWidth n Δ ≤ ε := by
  let d := side_three n
  obtain ⟨X,b⟩ := packed (Δ:=Δ) (ε:=ε) (hue d) (hue_ex d) (hue_ey d) {0}
    (by simp) (by simp) (fun x _ => four_centers (side_big n) x) (by simpa using trial)
  apply csSup_le
  · exact ⟨0,le_rfl,sub_eq_zero.mpr (at_zero _ _ h)⟩
  · intro μ m
    have a : difference n Δ μ ≤ (({0} : Finset (Sq (side n))).card : ℝ) * (ε-μ) :=
      variational μ b
    rw [m.2,card_singleton,Nat.cast_one,one_mul] at a
    exact sub_nonneg.mp a

theorem even_bound (n : ℕ) (even : 2 ∣ side n)
    (trial : ∀ x ∈ anchors (side_three n) even, Attains (ex (side n)) (ey (side n))
      Δ (block (ex (side n)) (ey (side n)) x) 5 ε) (μ : ℝ) :
    difference n Δ μ / volume n ≤ (ε-μ)/36 := by
  let d := side_three n
  obtain ⟨X,b⟩ := packed (Δ:=Δ) (ε:=ε) (hue d) (hue_ex d) (hue_ey d) (anchors d even)
    (anchor_color d even) (packing_disjoint d even (side_big n))
    (fun x _ => four_centers (side_big n) x) trial
  have v : 0 < (volume n:ℝ) := by
    have z := side_big n
    rw [spin_volume]; positivity
  rw [div_le_iff₀ v]
  apply (variational μ b).trans_eq
  rw [volume,tile_count d even (side_big n)]
  push_cast
  ring

theorem zero_agrees (h : -(1/2) ≤ Δ) : 0 ∈ agreement Δ := by
  refine ⟨le_rfl,?_⟩
  have eq (n : ℕ) : difference n Δ 0 / volume n = 0 := by
    rw [difference,at_zero _ _ h,sub_self,zero_div]
  simp only [eq]
  exact tendsto_const_nhds

theorem bulk_bound (h : -(1/2) ≤ Δ)
    (trial : ∀ n (even : 2 ∣ side n), ∀ x ∈ anchors (side_three n) even,
      Attains (ex (side n)) (ey (side n)) Δ (block (ex (side n)) (ey (side n)) x) 5 ε) :
    bulkWidth Δ ≤ ε := by
  refine csSup_le ⟨0,zero_agrees h⟩ ?_
  intro μ m
  by_contra! lt
  have neg : (ε-μ)/36 < 0 := by linarith
  obtain ⟨N,b⟩ := eventually_atTop.1 (m.2.eventually (lt_mem_nhds neg))
  let n := 2*N+1
  have even : 2 ∣ side n := by unfold side n; omega
  exact (not_lt_of_ge (even_bound n even (trial n even) μ)) (b n (by unfold n; omega))

end Kagome.Variational
