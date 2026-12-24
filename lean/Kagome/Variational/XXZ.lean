import Kagome.Variational.Factor
import Kagome.Plateau.Pauli

/-! The periodic XXZ model at transverse exchange one. The field acts on
all spins, and each triangle contributes its three bonds before any
restriction of the state. No lower bound on periods is used here. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset
open Plateau (Spins Cells first second third form form_add form_sum form_smul)

variable {E : Type} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  (u v : T) (Δ h : ℝ)

noncomputable def tri (B : E → E → Op E) (i j k : E) :=
  B i j + B j k + B k i

noncomputable def periodicSum (B : Spins T → Spins T → Op (Spins T)) :=
  ∑ f : Cells T, tri B (first v f) (second u f) (third f)

noncomputable def xxz : Op (Spins T) :=
  periodicSum u v (bond Δ) - (h:ℂ) • ∑ i : Spins T, sz i

noncomputable def relative : Op (Spins T) :=
  periodicSum u v (interaction Δ) + ((h-2*Δ : ℝ):ℂ) • flips

noncomputable def polarized (T : Type) [Fintype T] (Δ h : ℝ) : ℝ :=
  Fintype.card (Spins T) * (Δ - h) / 2

noncomputable def cost (ψ : State (Spins T)) : ℝ := form (relative u v Δ h) ψ

theorem xxz_one : xxz u v 1 h = Plateau.H u v 1 h := by
  rw [← Pauli.dictionary,Pauli.heisenberg,Pauli.totalZ,xxz,periodicSum]
  simp only [tri,bond_one,Complex.ofReal_one,one_smul]
  rfl

theorem tri_expand [DecidableEq E] (i j k : E) :
    tri (bond Δ) i j k = tri (interaction Δ) i j k + ((3:ℂ)*Δ/4) • (1 : Op E)
      - (Δ:ℂ) • (number i + number j + number k) := by
  simp only [tri,bond_expand]
  module

theorem periodic_expand :
    periodicSum u v (bond Δ) = periodicSum u v (interaction Δ)
      + ((Fintype.card (Spins T):ℂ)*Δ/2) • (1 : Op (Spins T)) -
        ((2:ℂ)*Δ) • flips := by
  unfold periodicSum
  simp only [tri_expand,sum_sub_distrib,sum_add_distrib,← smul_sum]
  rw [← sum_add_distrib,← sum_add_distrib,Plateau.count_both u v number,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  simp only [flips,Spins,Cells,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool]
  push_cast
  module

theorem xxz_expand :
    xxz u v Δ h = relative u v Δ h + (polarized T Δ h : ℂ) • (1 : Op (Spins T)) := by
  rw [xxz,periodic_expand,relative,polarized]
  simp only [sz,sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,flips]
  push_cast
  module

theorem xxz_form (ψ : State (Spins T)) :
    form (xxz u v Δ h) ψ = cost u v Δ h ψ + polarized T Δ h * mass ψ := by
  rw [xxz_expand,form_add]
  exact congrArg (_ + ·) (Plateau.form_eigen (A := (polarized T Δ h : ℂ) • (1 : Op (Spins T)))
    (ψ:=ψ) (e:=polarized T Δ h) rfl)

theorem cost_shift (μ : ℝ) {k : ℕ} {ψ : State (Spins T)} (s : Sector k ψ) :
    cost u v Δ (h-μ) ψ = cost u v Δ h ψ - μ * k * mass ψ := by
  have n : form flips ψ = (k:ℝ) * mass ψ := by
    apply Plateau.form_eigen (e:=(k:ℝ))
    rw [Complex.ofReal_natCast]
    exact (sector_number _ _).mp s
  simp only [cost,relative,form_add,form_smul,n]
  ring

end Kagome.Variational
