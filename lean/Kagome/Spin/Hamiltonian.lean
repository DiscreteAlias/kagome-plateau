import Kagome.Spin.Sites
import Kagome.Disk.Patch

/-! Spin-half exchange and the patch convention at saturation. The field is
3J/2 per incident triangle. Shifting by the polarized energy gives the
local operator of Section 3.1 with its actual hopping coefficient. -/
set_option autoImplicit false
namespace Kagome.Spin
open Kagome.Disk Finset

variable {E V F : Type} [DecidableEq E]

noncomputable def exchange (a b : E) : Op E :=
  sx a * sx b + sy a * sy b + sz a * sz b

noncomputable def fieldFace (a b c : E) : Op E :=
  exchange a b + exchange b c + exchange c a -
    (3/2 : ℂ) • (sz a + sz b + sz c)

noncomputable def Q (a b c : E) : Op E := raise a + raise b + raise c
noncomputable def Qdag (a b c : E) : Op E := lower a + lower b + lower c

noncomputable def localK (a b c : E) : Op E :=
  (1/2 : ℂ) • (Qdag a b c * Q a b c) +
    number a * number b + number b * number c + number c * number a

theorem exchange_expand {a b : E} (ab : a ≠ b) :
    exchange a b = (1/2 : ℂ) • (lower b * raise a + lower a * raise b) +
      (1/4 : ℂ) • (1 : Op E) - (1/2 : ℂ) • (number a + number b) + number a * number b := by
  rw [exchange, xy_identity, other_site ab]
  unfold sz
  simp only [mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
  module

theorem face_identity {a b c : E} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    fieldFace a b c = localK a b c - (3/2 : ℂ) • (1 : Op E) := by
  rw [fieldFace,exchange_expand ab,exchange_expand bc,exchange_expand ca]
  unfold sz localK Qdag Q
  simp only [add_mul,mul_add,lower_raise]
  module

variable [Fintype F]

/-- Full physical exchange with the face allocation of the field. -/
noncomputable def H (P : Patch V E F) (J : ℝ) : Op E :=
  (J : ℂ) • ∑ f, fieldFace (P.a f) (P.b f) (P.c f)

noncomputable def pol (F : Type) [Fintype F] (J : ℝ) : ℝ :=
  -(3/2) * J * Fintype.card F

noncomputable def relative (P : Patch V E F) (J : ℝ) : Op E :=
  H P J - (pol F J : ℂ) • (1 : Op E)

noncomputable def K (P : Patch V E F) : Op E :=
  ∑ f, localK (P.a f) (P.b f) (P.c f)

theorem shift_identity (P : Patch V E F) (J : ℝ) :
    relative P J = (J : ℂ) • K P := by
  unfold relative H K pol
  simp_rw [fun f => face_identity (P.dab f) (P.dbc f) (P.dca f)]
  rw [sum_sub_distrib, sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

theorem relative_apply (P : Patch V E F) (J : ℝ) (ψ : State E) :
    relative P J ψ = H P J ψ - (pol F J : ℂ) • ψ := rfl

theorem atPol_iff (P : Patch V E F) (J : ℝ) (ψ : State E) :
    H P J ψ = (pol F J : ℂ) • ψ ↔ relative P J ψ = 0 := by
  rw [relative_apply, sub_eq_zero]

theorem relative_zero_iff (P : Patch V E F) {J : ℝ} (hJ : 0 < J) (ψ : State E) :
    relative P J ψ = 0 ↔ K P ψ = 0 := by
  rw [shift_identity,LinearMap.smul_apply,smul_eq_zero]
  have ne : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
  simp only [ne,false_or]

end Kagome.Spin
