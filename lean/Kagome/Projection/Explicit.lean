import Kagome.Projection.Gap
import Kagome.Projection.Roots
import Kagome.Projection.Integral

/-! An explicit estimate for all shapes with at most L spins and L faces.
This is the local eigenvalue argument of §2.2, independent of routing. -/
set_option autoImplicit false
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Finset Polynomial

variable {V E F : Type} [DecidableEq E] [Fintype E] [Fintype F] (P : Patch V E F)

theorem doubled_split :
    ∃ z : Fin (2 ^ Fintype.card E) → ℂ,
      (doubled P).charpoly = ∏ i, (X - C (z i)) ∧
        ∀ i, ‖z i‖ ≤ 15 * Fintype.card F := by
  have hd : Module.finrank ℂ (Hilb E) = 2 ^ Fintype.card E := by
    simp only [Hilb,finrank_euclideanSpace,Fintype.card_finset]
  let b := ((matrix_symm P).eigenvectorBasis hd).toBasis.map (coords E)
  let z := fun i => (2 : ℂ) * (↑((matrix_symm P).eigenvalues hd i) : ℂ)
  have eq (i) : doubled P (b i) = z i • b i := by
    rw [doubled,LinearMap.smul_apply]
    change (2 : ℂ) • K P (coords E (((matrix_symm P).eigenvectorBasis hd) i)) = _
    rw [← coords_matrix,(matrix_symm P).apply_eigenvectorBasis hd i,map_smul,smul_smul]
    rfl
  exact ⟨z,basis_charpoly _ _ _ eq,fun i => doubled_bound P (b.ne_zero i) (eq i)⟩

/-- The long paper uses a deliberately weaker common bound. -/
noncomputable def floorGap (L : ℕ) : ℝ := ((100 * (L : ℝ)) ^ (2 ^ L : ℕ))⁻¹

theorem floor_pos {L : ℕ} (hl : 0 < L) : 0 < floorGap L := by
  unfold floorGap
  positivity

theorem eigen_product {μ : ℝ} (hp : 0 < μ) {ψ : State E} (nz : ψ ≠ 0)
    (eq : K P ψ = (μ : ℂ) • ψ) {L : ℕ} (hl : 0 < L) (hf : Fintype.card F ≤ L) :
    1 ≤ (2 * μ) * (15 * (L : ℝ)) ^ (2 ^ Fintype.card E - 1 : ℕ) := by
  have hev : (doubled P).HasEigenvalue (2 * (μ : ℂ)) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := ψ)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,nz⟩
    rw [doubled,LinearMap.smul_apply,eq,smul_smul]
  have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hev
  obtain ⟨z,split,hb⟩ := doubled_split P
  have cap (i) : ‖z i‖ ≤ 15 * (L : ℝ) :=
    (hb i).trans (by gcongr)
  have one : 1 ≤ 15 * (L : ℝ) := by exact_mod_cast (show 1 ≤ 15*L by omega)
  have ne : (2 : ℂ) * μ ≠ 0 := by exact_mod_cast (mul_pos (by norm_num : (0:ℝ) < 2) hp).ne'
  have h := root_bound (LinearMap.charpoly_monic (doubled P)).ne_zero (doubled_integer P)
    z split one cap ne root
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    ← Complex.ofReal_ofNat (n := 2),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2),Fintype.card_fin] at h
  exact h

theorem eigen_floor {μ : ℝ} (hp : 0 < μ) {ψ : State E} (nz : ψ ≠ 0)
    (eq : K P ψ = (μ : ℂ) • ψ) {L : ℕ} (hl : 0 < L)
    (he : Fintype.card E ≤ L) (hf : Fintype.card F ≤ L) : floorGap L ≤ μ := by
  let d := 2 ^ Fintype.card E - 1
  have expo : d + 1 ≤ 2 ^ L := by
    have mono := Nat.pow_le_pow_right (by decide : 0 < 2) he
    have p : (0 : ℕ) < 2 ^ Fintype.card E := by positivity
    unfold d
    omega
  have two : 2 ≤ 100 * (L : ℝ) := by exact_mod_cast (show 2 ≤ 100*L by omega)
  have small : 2 * (15 * (L : ℝ)) ^ d ≤ (100 * (L : ℝ)) ^ (2 ^ L : ℕ) := by
    apply le_trans _ (pow_le_pow_right₀ (le_trans (by norm_num) two) expo)
    rw [pow_succ']
    exact mul_le_mul two (pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) d)
      (by positivity) (by positivity)
  rw [floorGap,inv_le_iff_one_le_mul₀ (by positivity),mul_comm μ]
  calc
    1 ≤ 2 * μ * (15 * (L : ℝ)) ^ d := eigen_product P hp nz eq hl hf
    _ = 2 * (15 * (L : ℝ)) ^ d * μ := mul_right_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right small hp.le

theorem gap_floor (active : ∃ ψ, K P ψ ≠ 0) {L : ℕ} (hl : 0 < L)
    (he : Fintype.card E ≤ L) (hf : Fintype.card F ≤ L) : floorGap L ≤ gap P := by
  obtain ⟨hp,ψ,nz,h⟩ := gap_attained P active
  exact eigen_floor P hp nz h hl he hf

end Kagome.Projection
