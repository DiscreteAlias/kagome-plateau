import Kagome.Variational.XXZ

/-! At saturation the field term is one per flip. Reorganize it as
half a flip per incident triangle, retaining the full XXZ interaction. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset
open Plateau (Spins Cells first second third form form_add form_smul)

variable {E : Type} [DecidableEq E] (Δ : ℝ) (i j k : E)

noncomputable def pairs : Op E :=
  number i * number j + number j * number k + number k * number i

noncomputable def up3 : Op E := raise i + raise j + raise k
noncomputable def dn3 : Op E := lower i + lower j + lower k

noncomputable def localXXZ : Op E :=
  (1/2:ℂ) • (dn3 i j k * up3 i j k) + (Δ:ℂ) • pairs i j k

theorem interaction_hop (ne : i ≠ j) :
    interaction Δ i j = (1/2:ℂ) • (lower j * raise i + lower i * raise j) +
      (Δ:ℂ) • (number i * number j) := by
  rw [interaction,transverse,xy_identity,other_site ne]

theorem local_expand (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    localXXZ Δ i j k =
      tri (interaction Δ) i j k + (1/2:ℂ) • (number i + number j + number k) := by
  rw [tri,interaction_hop _ _ _ ij,interaction_hop _ _ _ jk,interaction_hop _ _ _ ki]
  simp only [localXXZ,pairs,dn3,up3,add_mul,mul_add,lower_raise]
  module

theorem local_zero {p : State E} (a : Plateau.TripleOK p i j k) : localXXZ Δ i j k p = 0 := by
  have z : up3 i j k p = 0 := funext a.1
  have off (l m : E) (ok : ∀ w, l ∈ w → m ∈ w → p w = 0) :
      (number l * number m) p = 0 := by
    rw [← Plateau.same_num,← Plateau.same_num]
    exact Plateau.pair_zero _ _ ok
  rw [localXXZ,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,z,map_zero,
    smul_zero,zero_add,LinearMap.smul_apply,pairs,LinearMap.add_apply,LinearMap.add_apply,
    off i j a.2.1,off j k a.2.2.1,off k i a.2.2.2,add_zero,add_zero,smul_zero]

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (u v : T)

theorem saturation :
    relative u v Δ (1+2*Δ) =
      ∑ f : Cells T, localXXZ Δ (first v f) (second u f) (third f) := by
  have eq (f : Cells T) := Plateau.all_different u v f
  have step (f : Cells T) := local_expand Δ _ _ _ (eq f).1 (eq f).2.1 (eq f).2.2
  simp only [step,relative,periodicSum,add_sub_cancel_right,Complex.ofReal_one,one_smul]
  rw [sum_add_distrib,← smul_sum,Plateau.count_both u v number]
  unfold flips
  module

theorem cost_zero {p : State (Spins T)}
    (a : ∀ f, Plateau.TripleOK p (first v f) (second u f) (third f)) :
    cost u v Δ (1+2*Δ) p = 0 := by
  have z : relative u v Δ (1+2*Δ) p = 0 := by
    rw [saturation,LinearMap.sum_apply]
    exact sum_eq_zero fun f _ => local_zero Δ _ _ _ (a f)
  simp [cost,form,z]

/-- Identifies the three quantities needed from the original integer vectors.
The hopping and pair terms are still full physical sums. -/
theorem costs_of_sector {p : State (Spins T)} {k : ℕ} (s : Sector k p) :
    cost u v Δ (1+2*Δ) p = k * mass p + form (periodicSum u v transverse) p +
      Δ * form (periodicSum u v (fun i j => number i * number j)) p := by
  have n : form flips p = (k:ℝ) * mass p := by
    apply Plateau.form_eigen (e:=(k:ℝ))
    rw [Complex.ofReal_natCast]
    exact (sector_number _ _).mp s
  have b : periodicSum u v (interaction Δ) = periodicSum u v transverse +
      (Δ:ℂ) • periodicSum u v (fun i j => number i * number j) := by
    unfold periodicSum
    rw [smul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    unfold tri interaction
    module
  rw [cost,relative,add_sub_cancel_right,Complex.ofReal_one,one_smul,b,form_add,
    form_add,form_smul,n]
  ring

end Kagome.Variational
