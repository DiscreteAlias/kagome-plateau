import Kagome.Plateau.EdgeBound

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Open boundary conditions on an induced subgraph. The inactive
coordinates are spectators. Both their fields and incident bonds are absent. -/
variable {E : Type} [DecidableEq E] (S : Finset E)

noncomputable def absent (i : E) : ℝ := if i ∈ S then 0 else 1
noncomputable def keepZ (i : E) : Operator E := if i ∈ S then spinZ i else 0
noncomputable def keepBond (i j : E) : Operator E :=
  if i ∈ S ∧ j ∈ S then bond i j else 0

noncomputable def keep3 (i j k : E) :=
  keepBond S i j + keepBond S j k + keepBond S k i

variable [Fintype E] {ψ : Vec E} (norm : size ψ = 1)
noncomputable def openMoment : Operator E := ∑ i, keepZ S i

omit [DecidableEq E] in
theorem zero_form (φ : Vec E) : form 0 φ = 0 := by simp [form]

include norm in
theorem missingZ (i : E) : |form (keepZ S i) ψ - form (spinZ i) ψ| ≤ absent S i := by
  by_cases hi : i ∈ S
  · simp [keepZ,absent,hi]
  simp only [keepZ,if_neg hi,zero_form,zero_sub,abs_neg,absent]
  exact (z_limit i ψ).trans_eq norm

include norm in
theorem missingBond (i j : E) :
    |form (keepBond S i j) ψ - form (bond i j) ψ| ≤ 2 * (absent S i + absent S j) := by
  have le : |form (bond i j) ψ| ≤ 2 := by simpa [norm] using bond_limit i j ψ
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [keepBond,absent,hi,hj,zero_form] <;> linarith only [le]

include norm in
theorem missing3 (i j k : E) :
    |form (keep3 S i j k) ψ - form (bonds3 i j k) ψ| ≤
      4 * (absent S i + absent S j + absent S k) := by
  have x := abs_le.mp (missingBond S norm i j)
  have y := abs_le.mp (missingBond S norm j k)
  have z := abs_le.mp (missingBond S norm k i)
  simp only [keep3,bonds3,form_add]
  rw [abs_le]
  constructor <;> linarith only [x,y,z]

theorem absent_sum : ∑ i, absent S i = (Fintype.card E : ℝ) - S.card := by
  have g (i : E) : absent S i = 1 - if i ∈ S then 1 else 0 := by
    unfold absent; split <;> simp
  simp [g,sum_sub_distrib]

include norm in
theorem moment_error :
    |form (openMoment S) ψ - form (moment E) ψ| ≤ (Fintype.card E : ℝ) - S.card := by
  rw [openMoment,moment,form_sum,form_sum,← sum_sub_distrib,← absent_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => missingZ S norm i)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T) (A : Finset (Spins T))

noncomputable def openExchange : Operator (Spins T) :=
  ∑ f : Cells T, keep3 A (first v f) (second u f) (third f)

noncomputable def openH (J h : ℝ) : Operator (Spins T) :=
  (J:ℂ) • openExchange u v A - (h:ℂ) • openMoment A

omit [DecidableEq T] in
theorem incidence_twice (z : Spins T → ℝ) :
    (∑ f : Cells T, (z (first v f) + z (second u f) + z (third f))) = 2 * ∑ e, z e := by
  have shift (d : T) (f : T → ℝ) :
      ∑ x, f (x+d) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight d) f
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,first,second,third,if_true,Bool.false_eq_true,if_false]
  simp only [sum_add_distrib,Spins,Fintype.sum_sum_type]
  rw [shift v (fun x => z (.inl x)),shift u (fun x => z (.inr (.inl x)))]
  ring

theorem exchange_error {φ : Vec (Spins T)} (unit : size φ = 1) :
    |form (openExchange u v A) φ - form (exchangeSum u v) φ| ≤
      8 * ((Fintype.card (Spins T) : ℝ) - A.card) := by
  rw [openExchange,exchangeSum,form_sum,form_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun f _ => missing3 A unit (first v f) (second u f) (third f))
  rw [← mul_sum,incidence_twice u v (absent A),absent_sum]
  exact le_of_eq (by ring)

noncomputable def toll (J h : ℝ) := 8*|J| + |h|

theorem surface (J h : ℝ) {φ : Vec (Spins T)} (unit : size φ = 1) :
    |form (openH u v A J h) φ - form (H u v J h) φ| ≤
      toll J h * ((Fintype.card (Spins T) : ℝ) - A.card) := by
  rw [openH,H,form_sub,form_sub,form_smul,form_smul,form_smul,form_smul]
  have x := mul_le_mul_of_nonneg_left (exchange_error u v A unit) (abs_nonneg J)
  have y := mul_le_mul_of_nonneg_left (moment_error A unit) (abs_nonneg h)
  rw [← abs_mul,abs_le] at x y
  rw [toll,abs_le]
  constructor <;> linarith only [x,y]

end Kagome.Plateau
