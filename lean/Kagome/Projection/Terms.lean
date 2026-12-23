import Kagome.Projection.Split

/-! Selected triangle terms on the ambient spins. Every rim spin is kept.
The Zeeman contribution is allocated by incidence, as in the local sum. -/
set_option autoImplicit false
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Finset

variable {V E F W : Type} [DecidableEq E] [DecidableEq W] (i : E ↪ W)
  (t : Exterior i) (ψ : State W)

theorem join_insert (s : Finset E) (e : E) :
    joinWord i t (insert e s) = insert (i e) (joinWord i t s) := by
  simp [joinWord]

theorem join_erase (s : Finset E) (e : E) :
    joinWord i t (s.erase e) = (joinWord i t s).erase (i e) := by
  ext x
  by_cases h : x = i e
  · subst x
    simp [mem_join]
  · simp [joinWord,h]

theorem slice_raise (e : E) : slice i t (raise (i e) ψ) = raise e (slice i t ψ) := by
  funext s
  simp only [slice_apply,raise_apply,mem_join,join_insert]

theorem slice_lower (e : E) : slice i t (lower (i e) ψ) = lower e (slice i t ψ) := by
  funext s
  simp only [slice_apply,lower_apply,mem_join,join_erase]

theorem slice_number (e : E) : slice i t (number (i e) ψ) = number e (slice i t ψ) := by
  funext s
  simp only [slice_apply,number_apply,mem_join]

theorem slice_localK (a b c : E) :
    slice i t (localK (i a) (i b) (i c) ψ) = localK a b c (slice i t ψ) := by
  simp only [localK,Q,Qdag,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
    map_add,map_smul,slice_raise,slice_lower,slice_number]

variable [Fintype F] (P : Patch V E F)

noncomputable def selected : Op W :=
  ∑ f, localK (i (P.a f)) (i (P.b f)) (i (P.c f))

noncomputable def selectedH (J : ℝ) : Op W :=
  (J : ℂ) • ∑ f, fieldFace (i (P.a f)) (i (P.b f)) (i (P.c f))

omit [DecidableEq E] in
theorem selected_shift (J : ℝ) :
    selectedH i P J - (pol F J : ℂ) • (1 : Op W) = (J : ℂ) • selected i P := by
  unfold selectedH selected pol
  simp_rw [fun f => face_identity (i.injective.ne (P.dab f)) (i.injective.ne (P.dbc f))
    (i.injective.ne (P.dca f))]
  rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

theorem slice_selected : slice i t (selected i P ψ) = K P (slice i t ψ) := by
  simp only [selected,K,LinearMap.sum_apply,map_sum,slice_localK]

variable [Fintype E]

theorem selected_eq : selected i P = extendOp i (K P) := by
  apply LinearMap.ext
  intro φ
  apply slice_ext i
  intro u
  rw [slice_selected,slice_extend]

variable [Fintype W]

noncomputable def cost : ℝ :=
  ∑ f, faceWeight (i (P.a f)) (i (P.b f)) (i (P.c f)) ψ

omit [Fintype E] [DecidableEq E] in
theorem selected_gram : bra ψ (selected i P ψ) = (cost i ψ P : ℂ) := by
  rw [selected,LinearMap.sum_apply,map_sum,cost,cast_sum]
  exact sum_congr rfl (fun _ _ => local_square _ _ _ _)

omit [Fintype E] [DecidableEq E] in
theorem selected_energy (J : ℝ) :
    (bra ψ (selectedH i P J ψ - (pol F J : ℂ) • ψ)).re = J * cost i ψ P := by
  change (bra ψ ((selectedH i P J - (pol F J : ℂ) • (1 : Op W)) ψ)).re = _
  rw [selected_shift,LinearMap.smul_apply,map_smul,smul_eq_mul,selected_gram,
    ← Complex.ofReal_mul,Complex.ofReal_re]

theorem split_cost : cost i ψ P = ∑ u, weight P (slice i u ψ) := by
  apply Complex.ofReal_injective
  rw [← selected_gram,split_bra i,cast_sum]
  exact sum_congr rfl (fun u _ => by rw [slice_selected,gram])

end Kagome.Projection
