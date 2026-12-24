import Kagome.Variational.Local

/-! Positivity down to Δ = -1/2. In the zero- and one-flip subspaces
the extremal triangle is a raising Gram form. In the two- and three-flip
subspaces it is a lowering Gram form. The exterior is arbitrary. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset
open Plateau (Spins form form_add form_smul)

variable {E : Type} [DecidableEq E] (i j k : E)

noncomputable def high (p : State E) : State E :=
  fun w => if (i ∈ w ∧ j ∈ w) ∨ (j ∈ w ∧ k ∈ w) ∨ (k ∈ w ∧ i ∈ w) then p w else 0

noncomputable def low (p : State E) : State E := p - high i j k p

set_option maxHeartbeats 1200000 in
theorem split_row (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (p : State E) (w : Finset E) :
    star (p w) * (dn3 i j k * up3 i j k - pairs i j k) p w =
      star (low i j k p w) * (dn3 i j k * up3 i j k) (low i j k p) w +
      star (high i j k p w) * (up3 i j k * dn3 i j k) (high i j k p) w := by
  by_cases a : i ∈ w <;> by_cases b : j ∈ w <;> by_cases c : k ∈ w <;>
    simp [pairs,low,high,up3,dn3,Module.End.mul_apply,number_apply,lower_apply,raise_apply,
      a,b,c,ij,jk,ki,ij.symm,jk.symm,ki.symm,erase_insert_of_ne] <;> ring_nf <;> simp

variable [Fintype E]

theorem split_gram (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (p : State E) :
    form (dn3 i j k * up3 i j k - pairs i j k) p =
      mass (up3 i j k (low i j k p)) + mass (dn3 i j k (high i j k p)) := by
  have x (r : State E) : form (dn3 i j k * up3 i j k) r = mass (up3 i j k r) := by
    change (bra r (Qdag i j k (Q i j k r))).re = _
    rw [Q_adjoint,bra_self,Complex.ofReal_re]
    rfl
  have y (r : State E) : form (up3 i j k * dn3 i j k) r = mass (dn3 i j k r) := by
    change (bra r (Q i j k (Qdag i j k r))).re = _
    rw [bra_swap,← Q_adjoint,bra_self,Complex.conj_ofReal,Complex.ofReal_re]
    rfl
  rw [← x,← y]
  simp only [form,split_row i j k ij jk ki,sum_add_distrib,Complex.add_re]

theorem triangle_pos (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {Δ : ℝ} (h : -(1/2) ≤ Δ) (p : State E) : 0 ≤ form (localXXZ Δ i j k) p := by
  have b : 0 ≤ form (pairs i j k) p := by
    rw [pairs,form_add,form_add,← Plateau.same_num,← Plateau.same_num,← Plateau.same_num]
    exact add_nonneg (add_nonneg (Plateau.pair_nonneg _ _ p)
      (Plateau.pair_nonneg _ _ p)) (Plateau.pair_nonneg _ _ p)
  have e : localXXZ Δ i j k =
      ((1/2:ℝ):ℂ) • (dn3 i j k * up3 i j k - pairs i j k) +
      ((Δ+1/2:ℝ):ℂ) • pairs i j k := by
    unfold localXXZ
    push_cast
    module
  rw [e,form_add,form_smul,form_smul,split_gram _ _ _ ij jk ki]
  exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mass_nonneg _) (mass_nonneg _)))
    (mul_nonneg (by linarith) b)

variable {T : Type} [AddCommGroup T] [DecidableEq T] [Fintype T] (u v : T)

theorem saturation_pos {Δ : ℝ} (h : -(1/2) ≤ Δ) (p : State (Spins T)) :
    0 ≤ cost u v Δ (1+2*Δ) p := by
  rw [cost,saturation,Plateau.form_sum]
  apply sum_nonneg
  intro f _
  obtain ⟨ij,jk,ki⟩ := Plateau.all_different u v f
  exact triangle_pos _ _ _ ij jk ki h p

end Kagome.Variational
