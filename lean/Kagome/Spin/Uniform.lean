import Kagome.Spin.Ground

/-! Compare the paper's positive patch operator with the induced open
sample in a uniform 3J field. Each rim spin needs one more half field. -/
set_option autoImplicit false
namespace Kagome.Spin
open Kagome.Disk Finset

variable {V E F : Type} [Fintype E] [DecidableEq E]

noncomputable def rim (P : Patch V E F) : Finset E := by
  classical
  exact univ.filter P.rim

omit [DecidableEq E] in
theorem on_rim (P : Patch V E F) (e : E) : e ∈ rim P ↔ P.rim e := by
  classical
  simp [rim]

variable [Fintype F]

theorem twice (P : Patch V E F) (reg : Regular P) (x : E → Op E) :
    (∑ f, (x (P.a f) + x (P.b f) + x (P.c f))) + ∑ e ∈ rim P, x e =
      (2 : ℂ) • ∑ e, x e := by
  classical
  have face (f : F) : x (P.a f) + x (P.b f) + x (P.c f) =
      ∑ e, if P.onFace f e then x e else 0 := by
    rw [← sum_filter]
    have sel : univ.filter (fun e => P.onFace f e) = {P.a f,P.b f,P.c f} := by
      ext e
      simp [Patch.onFace]
    rw [sel,sum_insert (by simp [P.dab f,(P.dca f).symm]),sum_pair (P.dbc f),add_assoc]
  simp_rw [face]
  rw [sum_comm, rim, sum_filter, ← sum_add_distrib,Finset.smul_sum]
  apply sum_congr rfl
  intro e _
  obtain ⟨f,hf⟩ := reg.covered e
  rw [show (2 : ℂ) = 1+1 by norm_num,add_smul,one_smul]
  by_cases one : P.rim e
  · rw [if_pos one,sum_eq_single_of_mem f (mem_univ _), if_pos hf]
    exact fun g _ ne => if_neg (fun hg => ne (one.unique hg hf))
  · obtain ⟨g,hg,ne⟩ : ∃ g, P.onFace g e ∧ g ≠ f := by
      by_contra! bad
      exact one ⟨f,hf,bad⟩
    rw [if_neg one,add_zero, ← sum_subset (subset_univ ({f,g} : Finset F))]
    · rw [sum_pair ne.symm,if_pos hf,if_pos hg]
    · intro i _ off
      apply if_neg
      intro hi
      rcases reg.atMostTwo e i f g hi hf hg with rfl | rfl | fg
      · exact off (by simp)
      · exact off (by simp)
      · exact ne fg.symm

/-- Uniform field on every spin, exchange on all three bonds per face. -/
noncomputable def uniformH (P : Patch V E F) (J : ℝ) : Op E :=
  (J : ℂ) • ((∑ f, (exchange (P.a f) (P.b f) + exchange (P.b f) (P.c f) +
    exchange (P.c f) (P.a f))) - (3 : ℂ) • ∑ e, sz e)

noncomputable def uniformPol (P : Patch V E F) (J : ℝ) : ℝ :=
  pol F J - 3/4 * J * (rim P).card

noncomputable def rimCount (P : Patch V E F) : Op E := ∑ e ∈ rim P, number e

noncomputable def uniformK (P : Patch V E F) : Op E := K P + (3/2 : ℂ) • rimCount P

theorem uniform_field (P : Patch V E F) (reg : Regular P) (J : ℝ) :
    uniformH P J = H P J - ((J : ℂ) * (3/2)) • ∑ e ∈ rim P, sz e := by
  have eq := twice P reg sz
  rw [uniformH,H]
  simp only [fieldFace,sum_sub_distrib,← Finset.smul_sum]
  rw [eq_sub_iff_add_eq.mpr eq]
  module

omit [Fintype F] in
theorem rim_z (P : Patch V E F) : (∑ e ∈ rim P, sz e) =
    ((rim P).card / 2 : ℂ) • (1 : Op E) - rimCount P := by
  unfold sz rimCount
  rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℂ]
  module

theorem uniform_shift (P : Patch V E F) (reg : Regular P) (J : ℝ) :
    uniformH P J - (uniformPol P J : ℂ) • (1 : Op E) = (J : ℂ) • uniformK P := by
  rw [uniform_field P reg,rim_z,uniformPol,uniformK,smul_add,← shift_identity,relative]
  push_cast
  module

/-- A site is forbidden if no down-spin set containing it has amplitude. -/
def Avoids (D : Finset E) (ψ : State E) : Prop :=
  ∀ s, ∀ e ∈ D, e ∈ s → ψ s = 0

omit [Fintype F] [Fintype E] in
theorem avoids_iff (D : Finset E) (ψ : State E) :
    Avoids D ψ ↔ ∀ e ∈ D, number e ψ = 0 := by
  constructor
  · intro h e he
    funext s
    rw [number_apply]
    split
    · exact h s e he ‹_›
    · rfl
  · intro h s e he hs
    have t := congrFun (h e he) s
    rwa [number_apply,if_pos hs] at t

omit [Fintype F] in
theorem one_square (e : E) (ψ : State E) : bra ψ (number e ψ) = (mass (number e ψ) : ℂ) := by
  have h := pair_square e e ψ
  rwa [number_idem] at h

noncomputable def uniformWeight (P : Patch V E F) (ψ : State E) : ℝ :=
  weight P ψ + 3/2 * ∑ e ∈ rim P, mass (number e ψ)

theorem uniform_gram (P : Patch V E F) (ψ : State E) :
    bra ψ (uniformK P ψ) = (uniformWeight P ψ : ℂ) := by
  rw [uniformK,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul,
    gram,rimCount,LinearMap.sum_apply,map_sum,uniformWeight,Complex.ofReal_add,
    Complex.ofReal_mul,cast_sum]
  simp only [one_square,Complex.ofReal_div,Complex.ofReal_ofNat]

theorem uniform_weight_zero (P : Patch V E F) (ψ : State E) :
    uniformWeight P ψ = 0 ↔ K P ψ = 0 ∧ Avoids (rim P) ψ := by
  have pos : 0 ≤ ∑ e ∈ rim P, mass (number e ψ) := sum_nonneg fun _ _ => mass_nonneg _
  rw [uniformWeight,avoids_iff]
  constructor
  · intro h
    have z : weight P ψ = 0 := by linarith [weight_nonneg P ψ]
    have r : (∑ e ∈ rim P, mass (number e ψ)) = 0 := by linarith
    exact ⟨cancels_kernel (weight_zero z),fun e he => (mass_zero _).mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => mass_nonneg _)).mp r e he)⟩
  · rintro ⟨h,a⟩
    rw [kernel_weight h,sum_eq_zero (fun e he => (mass_zero _).mpr (a e he)),mul_zero,zero_add]

theorem uniform_kernel (P : Patch V E F) (ψ : State E) :
    uniformK P ψ = 0 ↔ K P ψ = 0 ∧ Avoids (rim P) ψ := by
  constructor
  · intro h
    apply (uniform_weight_zero P ψ).mp
    apply Complex.ofReal_injective
    rw [← uniform_gram,h,map_zero,Complex.ofReal_zero]
  · rintro ⟨h,a⟩
    rw [uniformK,LinearMap.add_apply,LinearMap.smul_apply,h,rimCount,LinearMap.sum_apply,
      sum_eq_zero ((avoids_iff _ _).mp a),smul_zero,add_zero]

theorem uniform_mean (P : Patch V E F) (reg : Regular P) (J : ℝ) (ψ : State E) :
    mean (uniformH P J) ψ = uniformPol P J * mass ψ + J * uniformWeight P ψ := by
  have eq := sub_eq_iff_eq_add.mp (uniform_shift P reg J)
  rw [mean,eq,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    uniform_gram,bra_self,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_add,Complex.ofReal_re,add_comm]

theorem uniform_ground (P : Patch V E F) (reg : Regular P) {J : ℝ} (hJ : 0 < J) (ψ : State E) :
    Ground (uniformH P J) ψ ↔ mass ψ = 1 ∧ K P ψ = 0 ∧ Avoids (rim P) ψ := by
  have low (φ : State E) (u : mass φ = 1) : uniformPol P J ≤ mean (uniformH P J) φ := by
    rw [uniform_mean P reg,u,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hJ.le (add_nonneg (weight_nonneg P φ)
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mass_nonneg _))))
  have vac : mean (uniformH P J) (ket ∅) = uniformPol P J := by
    have avoid : Avoids (rim P) (ket ∅) := by
      intro s e _ he
      exact if_neg (nonempty_iff_ne_empty.mp ⟨e,he⟩)
    rw [uniform_mean P reg,ket_mass,mul_one,(uniform_weight_zero P _).mpr
      ⟨cancels_kernel (vacuum_cancels P),avoid⟩,mul_zero,add_zero]
  rw [min_iff _ _ low _ (ket_mass ∅) vac]
  apply and_congr_right
  intro u
  rw [uniform_mean P reg,u,mul_one,add_eq_left,mul_eq_zero,uniform_weight_zero]
  simp only [hJ.ne',false_or]

end Kagome.Spin
