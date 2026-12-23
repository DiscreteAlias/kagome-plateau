import Kagome

set_option autoImplicit false
set_option synthInstance.maxSize 1024

open Kagome Kagome.Plateau Kagome.Projection.Periodic Kagome.Color

/- Import the public theorem with no model hypotheses. -/
example (J : ℝ) (pos : 0 < J) : ∃ h : ℝ, Periodic J h ∧ Thermodynamic J h := by
  obtain ⟨c,_,allJ⟩ := seven_ninths
  obtain ⟨nonempty,interval⟩ := allJ J pos
  obtain ⟨h,lo,hi⟩ := exists_between nonempty
  exact ⟨h,interval h lo hi⟩

variable {J h : ℝ} (pos : 0 < J) (lo : (3-width)*J < h) (hi : h < 3*J)
include pos lo hi

example {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T)
    (g : Generated u v) (p : Compatible u v) (s : SystoleAtLeast u v (100*2^100)) :
    ∃ Φ : ZMod 3 → Spin.State (Site T), LinearIndependent ℂ Φ ∧
      ∀ a, Ground (H u v J h) (Φ a) ∧ fraction (Φ a) = 7/9 := by
  let χ := paint g p
  refine ⟨periodicState u v χ.hue,independent u v χ.hue χ.east χ.north s,fun a => ?_⟩
  have ground := three_states u v g p s pos lo hi a
  exact ⟨ground,((periodic_plateau pos lo hi T u v g p s).2 _ ground).2.2.2.1⟩

example (ε : ℝ) (ep : 0 < ε) : ∃ n : ℕ, ∀ x y : ℕ, n ≤ x → n ≤ y →
    ∀ ψ, Ground (openBox x y J h) ψ →
      |form (openMoment (active x y)) ψ / ((3:ℝ) * x * y / 2) - 7/9| < ε := by
  obtain ⟨n,hn⟩ := (open_plateau pos lo hi).2 ε ep
  refine ⟨n,fun x y hx hy ψ g => ?_⟩
  simpa only [active_count,Nat.cast_mul,Nat.cast_ofNat] using (hn x y hx hy ψ g).2.2

/- Both side lengths can exceed any prescribed lower bound. This constructs
a family in the domain of the periodic assertion without evaluating 2^100. -/
example (m n : ℕ) (hm : 100*2^100 ≤ m) (hn : 100*2^100 ≤ n) :
    let u := right (pad m) (pad n)
    let v := above (pad m) (pad n)
    ∃ ψ, Ground (H u v J h) ψ ∧ fraction ψ = 7/9 := by
  have hc := box_colors (padding (x:=m)) (padding (x:=n))
  let p : Paint (right (pad m) (pad n)) (above (pad m) (pad n)) :=
    ⟨boxPaint padding padding,hc.1,hc.2⟩
  have main := periodic_plateau pos lo hi _ _ _ (generated_box (pad m) (pad n))
    (paint_compatible p) (periods_box (hm.trans (larger m).1.le) (hn.trans (larger n).1.le))
  obtain ⟨ψ,g⟩ := main.1
  exact ⟨ψ,g,(main.2 ψ g).2.2.2.1⟩

/- Saturation has a variational meaning. The all-up word attains the
maximum moment among all unit vectors, including superpositions. -/
omit pos lo hi in
example (E : Type) [Fintype E] [DecidableEq E] :
    IsGreatest {m : ℝ | ∃ ψ : Vec E, size ψ = 1 ∧ form (moment E) ψ = m}
      ((Fintype.card E : ℝ)/2) := by
  have vac : Pure 0 (Spin.ket (∅ : Finset E)) := by
    intro w ne
    exact if_neg (show w ≠ ∅ from fun eq => ne (by simp [eq]))
  have unit : size (Spin.ket (∅ : Finset E)) = 1 := Spin.ket_mass _
  refine ⟨⟨Spin.ket ∅,unit,?_⟩,?_⟩
  · simp [moment_form vac unit,spinValue]
  · rintro _ ⟨ψ,n,rfl⟩
    have eq : (Fintype.card E : ℝ)/2 =
        ∑ k ∈ levels E, ((Fintype.card E : ℝ)/2) * size (piece ψ k) := by
      rw [← Finset.mul_sum,size_split,n,mul_one]
    rw [← form_split moment_preserves,eq]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [form_eigen (moment_eigen (pure_piece ψ k))]
    refine mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg k)) ?_
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
