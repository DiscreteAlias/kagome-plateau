import Kagome.Plateau.Open

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! A finite surface bound controls both observables on any induced
subgraph, including entangled states on the inactive coordinates. -/
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T)
  (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1) (a : Color3)
  {c J h : ℝ} (floor : Floor u v c) (pos : 0 < J)
  (lo : (3-c)*J < h) (hi : h < 3*J)
  (A : Finset (Spins T)) {φ : Vec (Spins T)} (g : Ground (openH u v A J h) φ)

noncomputable def missing {E : Type} [Fintype E] (S : Finset E) : ℝ :=
  (Fintype.card E : ℝ) - S.card

omit [AddCommGroup T] [DecidableEq T] in
theorem missing_nonneg : 0 ≤ missing A :=
  sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ A))

theorem field_line (ψ : Vec (Spins T)) (J h d : ℝ) :
    form (H u v J (h+d)) ψ = form (H u v J h) ψ - d * form (moment (Spins T)) ψ := by
  rw [shift_form,shift_form]; ring

theorem density_line (J h d : ℝ) :
    density J (h+d) = density J h - d * (7/18) := by unfold density; ring

theorem open_line (ψ : Vec (Spins T)) (J h d : ℝ) :
    form (openH u v A J (h+d)) ψ =
      form (openH u v A J h) ψ - d * form (openMoment A) ψ := by
  rw [openH,openH,form_sub,form_sub,form_smul,form_smul,form_smul]; ring

include hu hv g in
theorem trial : form (openH u v A J h) φ ≤
    Fintype.card (Spins T) * density J h + toll J h * missing A := by
  have le := (abs_le.mp (surface u v A J h (crystal_unit u v χ 0))).2
  rw [crystal_value u v χ hu hv,density_formula u χ hu] at le
  exact (g.2 _ (crystal_unit u v χ 0)).trans (sub_le_iff_le_add'.mp le)

include hu floor pos lo hi in
theorem open_lower (unit : size φ = 1) :
    Fintype.card (Spins T) * density J h - toll J h * missing A ≤ form (openH u v A J h) φ := by
  have reg := lower_all u v floor pos lo hi φ
  rw [density_formula u χ hu,unit,mul_one] at reg
  have le := (abs_le.mp (surface u v A J h unit)).1
  unfold missing
  linarith only [reg,le]

include hu hv g floor pos lo hi

theorem energy_surface :
    |form (openH u v A J h) φ - A.card * density J h| ≤
      (toll J h + |density J h|) * missing A := by
  have upper := trial u v χ hu hv A g
  have low := open_lower u v χ hu floor pos lo hi A g.1
  have extra := mul_le_mul_of_nonneg_right (le_abs_self (density J h)) (missing_nonneg A)
  have other := mul_le_mul_of_nonneg_right (neg_le_abs (density J h)) (missing_nonneg A)
  unfold missing at *
  rw [abs_le]
  constructor <;> linarith only [upper,low,extra,other]

theorem magnetic_surface {d : ℝ} (dp : 0 < d)
    (ml : (3-c)*J < h-d) (mh : h+d < 3*J) :
    |form (openMoment A) φ - A.card * (7/18:ℝ)| ≤
      ((2*toll J h + d) / d + 7/18) * missing A := by
  have low := lower_all u v floor pos (show (3-c)*J < h + -d by linarith only [ml])
    (show h + -d < 3*J by linarith only [dp,hi]) φ
  have high := lower_all u v floor pos (show (3-c)*J < h+d by linarith only [dp,lo]) mh φ
  rw [g.1,mul_one,density_formula u χ hu,density_line,field_line] at low high
  have t := trial u v χ hu hv A g
  have b := (abs_le.mp (surface u v A J h g.1)).1
  have m := abs_le.mp (moment_error A g.1)
  have miss := missing_nonneg A
  have left := mul_le_mul_of_nonneg_left m.1 dp.le
  have right := mul_le_mul_of_nonneg_left m.2 dp.le
  have x := mul_nonneg dp.le miss
  have scale : d * (((2*toll J h + d)/d + 7/18) * missing A) =
      (2*toll J h+d+d*(7/18)) * missing A := by
    rw [← mul_assoc,mul_add,mul_div_cancel₀ _ dp.ne']
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ dp <;>
    simp only [mul_neg,scale] <;>
    unfold missing at * <;> linarith only [low,high,t,b,left,right,x]

end Kagome.Plateau
