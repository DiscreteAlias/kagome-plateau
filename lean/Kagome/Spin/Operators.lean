import Kagome.Spin.Uniform

/-! Self-adjointness in the orthonormal subset basis. The sector
commutation identities here hold on arbitrary input vectors. -/
set_option autoImplicit false
namespace Kagome.Spin
open Kagome.Disk Finset
open scoped ComplexConjugate

variable {E V F : Type} [DecidableEq E] [Fintype E]

def Hermitian (A : Op E) : Prop := ∀ ψ φ, bra ψ (A φ) = bra (A ψ) φ

omit [DecidableEq E] in
theorem bra_swap (ψ φ : State E) : bra ψ φ = conj (bra φ ψ) := by
  simp [bra,map_sum,mul_comm]

omit [DecidableEq E] in
theorem bra_real (a : ℝ) (ψ φ : State E) : bra ((a : ℂ) • ψ) φ = (a : ℂ) * bra ψ φ := by
  rw [bra_swap,map_smul,smul_eq_mul,map_mul,Complex.conj_ofReal,← bra_swap]

omit [DecidableEq E] in
theorem Hermitian.add {A B : Op E} (a : Hermitian A) (b : Hermitian B) : Hermitian (A+B) := by
  intro ψ φ
  rw [LinearMap.add_apply,map_add,LinearMap.add_apply,bra_add,a ψ φ,b ψ φ]

omit [DecidableEq E] in
theorem Hermitian.scale {A : Op E} (h : Hermitian A) (a : ℝ) : Hermitian ((a : ℂ) • A) := by
  intro ψ φ
  rw [LinearMap.smul_apply,LinearMap.smul_apply,bra_real,map_smul,smul_eq_mul,h ψ φ]

omit [DecidableEq E] in
theorem Hermitian.sum {ι : Type} (s : Finset ι) (A : ι → Op E) (h : ∀ i, Hermitian (A i)) :
    Hermitian (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ψ φ
    rw [sum_empty,LinearMap.zero_apply,LinearMap.zero_apply,map_zero,bra_swap,map_zero,map_zero]
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i).add ih

theorem pair_hermitian (e d : E) : Hermitian (number e * number d) := by
  intro ψ φ
  rw [Module.End.mul_apply,number_adjoint,number_adjoint, numbers_commute]
  rfl

theorem gram_hermitian (a b c : E) : Hermitian (Qdag a b c * Q a b c) := by
  intro ψ φ
  simp only [Module.End.mul_apply]
  rw [Q_adjoint,bra_swap (Qdag a b c _),Q_adjoint,← bra_swap]

theorem local_hermitian (a b c : E) : Hermitian (localK a b c) := by
  have q := (gram_hermitian a b c).scale (1/2)
  push_cast at q
  exact ((q.add (pair_hermitian a b)).add (pair_hermitian b c)).add (pair_hermitian c a)

variable [Fintype F]

theorem K_hermitian (P : Patch V E F) : Hermitian (K P) :=
  Hermitian.sum _ _ (fun _ => local_hermitian _ _ _)

theorem H_hermitian (P : Patch V E F) (J : ℝ) : Hermitian (H P J) := by
  have h := shift_identity P J
  unfold relative at h
  rw [sub_eq_iff_eq_add.mp h]
  exact ((K_hermitian P).scale J).add
    (Hermitian.scale (A := (1 : Op E)) (fun _ _ => rfl) _)

theorem uniform_hermitian (P : Patch V E F) (reg : Regular P) (J : ℝ) :
    Hermitian (uniformH P J) := by
  have r : Hermitian (rimCount P) := Hermitian.sum _ _ number_adjoint
  have d := r.scale (3/2)
  push_cast at d
  rw [sub_eq_iff_eq_add.mp (uniform_shift P reg J)]
  exact (((K_hermitian P).add d).scale J).add
    (Hermitian.scale (A := (1 : Op E)) (fun _ _ => rfl) _)

def Conserves (A : Op E) : Prop := ∀ k, ∀ ψ : State E, A (project k ψ) = project k (A ψ)

omit [Fintype E] [DecidableEq E] in
theorem Conserves.add {A B : Op E} (a : Conserves A) (b : Conserves B) : Conserves (A+B) := by
  intro k ψ
  rw [LinearMap.add_apply,LinearMap.add_apply,map_add,a k ψ,b k ψ]

omit [Fintype E] [DecidableEq E] in
theorem Conserves.scale {A : Op E} (h : Conserves A) (c : ℂ) : Conserves (c • A) := by
  intro k ψ
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,h k ψ]

omit [Fintype E] [DecidableEq E] in
theorem Conserves.sum {ι : Type} (s : Finset ι) (A : ι → Op E) (h : ∀ i, Conserves (A i)) :
    Conserves (∑ i ∈ s, A i) := by
  intro k ψ
  rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  exact sum_congr rfl (fun i _ => h i k ψ)

omit [Fintype E] in
theorem number_conserves (e : E) : Conserves (number e) := by
  intro k ψ
  funext s
  by_cases h : e ∈ s <;> simp [project_apply,number_apply,h]

omit [Fintype E] in
theorem diagonal_conserves (e d : E) : Conserves (number e * number d) := by
  intro k ψ
  rw [Module.End.mul_apply,Module.End.mul_apply,number_conserves d k ψ,
    number_conserves e k (number d ψ)]

omit [Fintype E] in
theorem hop_conserves (e d : E) : Conserves (lower e * raise d) := by
  intro k ψ
  funext s
  simp only [Module.End.mul_apply,lower_apply,raise_apply,project_apply]
  by_cases h : e ∈ s
  · by_cases hd : d ∈ s.erase e
    · simp [h,hd]
    · have pos := card_pos.mpr (show s.Nonempty from ⟨e,h⟩)
      have size : (insert d (s.erase e)).card = s.card := by
        rw [card_insert_of_notMem hd,card_erase_of_mem h]
        omega
      simp [h,hd,size]
  · simp [h]

omit [Fintype E] in
theorem local_conserves (a b c : E) : Conserves (localK a b c) := by
  have h (e : E) : Conserves (lower e * Q a b c) := by
    rw [Q,mul_add,mul_add]
    exact ((hop_conserves e a).add (hop_conserves e b)).add (hop_conserves e c)
  rw [localK,Qdag,add_mul,add_mul]
  exact ((((((h a).add (h b)).add (h c)).scale _).add (diagonal_conserves a b)).add
    (diagonal_conserves b c)).add (diagonal_conserves c a)

omit [Fintype E] in
theorem K_conserves (P : Patch V E F) : Conserves (K P) :=
  Conserves.sum _ _ (fun _ => local_conserves _ _ _)

omit [Fintype E] in
theorem H_conserves (P : Patch V E F) (J : ℝ) : Conserves (H P J) := by
  have h := shift_identity P J
  unfold relative at h
  rw [sub_eq_iff_eq_add.mp h]
  exact ((K_conserves P).scale _).add
    (Conserves.scale (A := (1 : Op E)) (fun _ _ => rfl) _)

theorem uniform_conserves (P : Patch V E F) (reg : Regular P) (J : ℝ) :
    Conserves (uniformH P J) := by
  have r : Conserves (rimCount P) := Conserves.sum _ _ number_conserves
  rw [sub_eq_iff_eq_add.mp (uniform_shift P reg J)]
  exact (((K_conserves P).add (r.scale _)).scale _).add
    (Conserves.scale (A := (1 : Op E)) (fun _ _ => rfl) _)

end Kagome.Spin
