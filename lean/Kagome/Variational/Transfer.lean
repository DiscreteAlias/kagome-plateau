import Kagome.Variational.Chart
import Kagome.Variational.Width

/-! One local witness suffices at every size and translation. There are no
matrix elements, spectral assumptions or limiting arguments left to
check on a torus after the three finite patch sums are certified. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset Projection.Periodic
open Plateau (Spins Cells first second third form form_add)

abbrev PatchState := State (Spins Plane)

noncomputable def faceValue (p : PatchState) (Δ : ℝ) (f : Cells Plane) : ℝ :=
  localBond patch29 p Δ (first northStep f) (second eastStep f) +
  localBond patch29 p Δ (second eastStep f) (third f) +
  localBond patch29 p Δ (third f) (first northStep f)

noncomputable def patchValue (p : PatchState) (Δ : ℝ) : ℝ :=
  ∑ f ∈ faces29, faceValue p Δ f

variable {L : ℕ} [NeZero L] {p : PatchState} (x : Sq L) (Δ : ℝ)

theorem chart_term (big : 9 ≤ L) (a : On patch29 p) {f : Cells Plane} (m : f ∈ faces29) :
    form (tri (interaction Δ) (first (ey L) (faceMap x f))
      (second (ex L) (faceMap x f)) (third (faceMap x f))) (lift patch29 (siteMap x) p) =
      faceValue p Δ f := by
  have z (i) (h : i ∈ ({first northStep f,second eastStep f,third f} : Finset (Spins Plane))) :
      Faithful patch29 (siteMap x) i :=
    fun _ b => site_inj x big (patch_in_halo b) (mem_biUnion.mpr ⟨f,m,h⟩)
  have l := z (first northStep f) (by simp)
  have r := z (second eastStep f) (by simp)
  have k := z (third f) (by simp)
  have d := patch_inj x big
  obtain ⟨i,j,t⟩ := map_triangle x f
  have ne := Plateau.all_different (ex L) (ey L) (faceMap x f)
  rw [i,j,t] at ne
  rw [i,j,t,tri,form_add,form_add,lift_bond d a l r ne.1,lift_bond d a r k ne.2.1,
    lift_bond d a k l ne.2.2]
  rfl

theorem outside_term (p : PatchState) {f : Cells (Sq L)} (out : f ∉ faces29.image (faceMap x)) :
    form (tri (interaction Δ) (first (ey L) f) (second (ex L) f) (third f))
      (lift patch29 (siteMap x) p) = 0 := by
  let r := lift patch29 (siteMap x) p
  have z {i j : Spins (Sq L)} (ne : i ≠ j) (m : (torus (ex L) (ey L)).onFace f i) :
      form (interaction Δ i j) r = 0 := by
    have frozen : Frozen i r := (lift_on _ _ _).frozen (fun h => out (hits_chart x h m))
    change (bra r (interaction Δ i j r)).re = 0
    rw [frozen.interaction_zero ne,Complex.zero_re]
  obtain ⟨ij,jk,ki⟩ := Plateau.all_different (ex L) (ey L) f
  rw [tri,form_add,form_add,z ij (.inl rfl),z jk (.inr (.inl rfl)),z ki (.inr (.inr rfl)),
    add_zero,add_zero]

theorem exchange_chart (big : 9 ≤ L) (a : On patch29 p) :
    form (periodicSum (ex L) (ey L) (interaction Δ)) (lift patch29 (siteMap x) p) =
      patchValue p Δ := by
  rw [periodicSum,Plateau.form_sum,
    ← sum_subset (subset_univ (faces29.image (faceMap x))) (fun _ _ e => outside_term x Δ p e),
    sum_image (face_inj x big)]
  exact sum_congr rfl fun _ m => chart_term x Δ big a m

/-- Isolated cost after normalization, with no lattice-size dependence. -/
theorem one_block (big : 9 ≤ L) (a : On patch29 p) (s : Sector 5 p)
    (pos : 0 < weightD patch29 p) :
    Attains (ex L) (ey L) Δ (block (ex L) (ey L) x) 5
      ((5 * weightD patch29 p + patchValue p Δ) / weightD patch29 p) := by
  let r := lift patch29 (siteMap x) p
  have d := patch_inj x big
  have n : mass r = weightD patch29 p := lift_mass d p
  have nz : r ≠ 0 := fun z => pos.ne' (n.symm.trans ((mass_zero r).mpr z))
  have sec : Sector 5 r := lift_sector d s
  have f : form flips r = 5 * mass r := by
    apply Plateau.form_eigen (e:=5)
    simpa using (sector_number 5 r).mp sec
  have e : cost (ex L) (ey L) Δ (1+2*Δ) r =
      5 * weightD patch29 p + patchValue p Δ := by
    rw [cost,relative,add_sub_cancel_right,Complex.ofReal_one,one_smul,form_add,f,n,
      exchange_chart x Δ big a,add_comm]
  have t := normalize (ex L) (ey L) Δ (lift_on patch29 (siteMap x) p) sec nz
  rw [chart_image,e,n] at t
  exact t

theorem local_affine (p : PatchState) (i j : Spins Plane) :
    localBond patch29 p Δ i j =
      localBond patch29 p 0 i j + Δ * (localBond patch29 p 1 i j - localBond patch29 p 0 i j) := by
  simp only [localBond,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul,add_zero,
    Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem patch_affine (p : PatchState) :
    patchValue p Δ = patchValue p 0 + Δ * (patchValue p 1 - patchValue p 0) := by
  unfold patchValue
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  unfold faceValue
  rw [local_affine Δ,local_affine Δ,local_affine Δ]
  ring

end Kagome.Variational
