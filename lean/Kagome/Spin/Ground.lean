import Kagome.Spin.Support

/-! Variational ground states of the actual (unshifted) patch Hamiltonian.
A state witnessing a measurement usually has many other nonzero entries. -/
set_option autoImplicit false
namespace Kagome.Spin
open Kagome.Disk Kagome.Span.Grid Finset

variable {E V F : Type} [DecidableEq E] [Fintype E]

noncomputable def mean (A : Op E) (ψ : State E) : ℝ := (bra ψ (A ψ)).re

def Ground (A : Op E) (ψ : State E) : Prop :=
  mass ψ = 1 ∧ ∀ φ : State E, mass φ = 1 → mean A ψ ≤ mean A φ

omit [DecidableEq E] in
theorem min_iff (A : Op E) (b : ℝ) (low : ∀ ψ : State E, mass ψ = 1 → b ≤ mean A ψ)
    (vac : State E) (unit : mass vac = 1) (attained : mean A vac = b) (ψ : State E) :
    Ground A ψ ↔ mass ψ = 1 ∧ mean A ψ = b := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u,le_antisymm ((h vac unit).trans_eq attained) (low ψ u)⟩
  · rintro ⟨u,h⟩
    exact ⟨u,fun φ v => h.trans_le (low φ v)⟩

variable [Fintype F] {J : ℝ}

theorem mean_shift (P : Patch V E F) (J : ℝ) (ψ : State E) :
    mean (H P J) ψ = energy P J ψ + pol F J * mass ψ := by
  rw [mean,energy,relative_apply,map_sub,map_smul,smul_eq_mul,bra_self,← Complex.ofReal_mul,
    Complex.sub_re,Complex.ofReal_re,sub_add_cancel]

theorem ground_iff (P : Patch V E F) (hJ : 0 < J) (ψ : State E) :
    Ground (H P J) ψ ↔ mass ψ = 1 ∧ K P ψ = 0 := by
  have low (φ : State E) (u : mass φ = 1) : pol F J ≤ mean (H P J) φ := by
    rw [mean_shift,u,mul_one]
    exact le_add_of_nonneg_left (energy_nonneg P hJ.le φ)
  have vac : mean (H P J) (ket ∅) = pol F J := by
    rw [mean_shift,ket_mass,mul_one,(energy_zero_iff P hJ _).mpr
      (cancels_kernel (vacuum_cancels P)),zero_add]
  rw [min_iff _ _ low _ (ket_mass ∅) vac]
  apply and_congr_right
  intro u
  rw [mean_shift,u,mul_one,add_eq_right,energy_zero_iff P hJ]

theorem gridGround {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hJ : 0 < J)
    (s : Finset (Edge m n)) :
    (∃ ψ : State (Edge m n), Ground (H (grid m n) J) ψ ∧ 0 < Complex.normSq (ψ s)) ↔
      ∃ r, Routing (grid m n) (listed s) r := by
  simp only [ground_iff _ hJ,and_assoc]
  simpa only [energy_zero_iff _ hJ] using gridEnergy hm hn hJ s

/-- A basis vector with any down spin cannot itself be in the kernel.
Take a face containing that spin and remove it to see an uncanceled row. -/
theorem ket_kernel (P : Patch V E F) (reg : Regular P) (s : Finset E) :
    K P (ket s) = 0 ↔ s = ∅ := by
  rw [kernel_iff]
  refine ⟨?_,fun e => e.symm ▸ vacuum_cancels P⟩
  intro h
  by_contra bad
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr bad
  obtain ⟨f,hf⟩ := reg.covered e
  have eq := congrFun (h f) (s.erase e)
  have atE : raise e (ket s) (s.erase e) = 1 := by
    rw [raise_apply,if_neg (notMem_erase _ _),insert_erase he,ket_at]
  have other (d : E) (ne : e ≠ d) : raise d (ket s) (s.erase e) = 0 := by
    rw [raise_apply]
    split
    · rfl
    · refine if_neg ?_
      intro eq
      have : e ∈ insert d (s.erase e) := eq.symm ▸ he
      exact ne ((mem_insert.mp this).resolve_right (notMem_erase _ _))
  simp only [Q,LinearMap.add_apply,Pi.add_apply,Pi.zero_apply] at eq
  rcases hf with rfl | rfl | rfl
  · rw [atE,other _ (P.dab f),other _ (P.dca f).symm] at eq
    simp at eq
  · rw [atE,other _ (P.dab f).symm,other _ (P.dbc f)] at eq
    simp at eq
  · rw [atE,other _ (P.dbc f).symm,other _ (P.dca f)] at eq
    simp at eq

end Kagome.Spin
