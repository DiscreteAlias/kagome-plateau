import Kagome.Projection.Local
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Integer structure and a row bound for twice the triangle sum. We work
on integer-valued vectors and in the coordinate maximum norm here. -/
set_option autoImplicit false
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Finset

variable {E V F : Type}

def IntegralState (ψ : State E) : Prop := ∀ s, ∃ z : ℤ, ψ s = z

def RowControl (A : Op E) (b : ℝ) : Prop :=
  (∀ ψ, IntegralState ψ → IntegralState (A ψ)) ∧
  (∀ (ψ : State E) (r : ℝ), 0 ≤ r → (∀ s, ‖ψ s‖ ≤ r) → ∀ s, ‖A ψ s‖ ≤ b * r)

variable {A B : Op E} {a b : ℝ}

theorem RowControl.add (ha : RowControl A a) (hb : RowControl B b) :
    RowControl (A+B) (a+b) := by
  constructor
  · intro ψ h s
    obtain ⟨i,hi⟩ := ha.1 ψ h s
    obtain ⟨j,hj⟩ := hb.1 ψ h s
    exact ⟨i+j,by rw [LinearMap.add_apply,Pi.add_apply,hi,hj,Int.cast_add]⟩
  · intro ψ r hr h s
    rw [LinearMap.add_apply,Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha.2 ψ r hr h s) (hb.2 ψ r hr h s))

theorem RowControl.mul (ha : RowControl A a) (hb : RowControl B b) (pos : 0 ≤ b) :
    RowControl (A*B) (a*b) := by
  refine ⟨fun ψ h => ha.1 _ (hb.1 ψ h),?_⟩
  intro ψ r hr h s
  rw [mul_assoc]
  exact ha.2 _ _ (mul_nonneg pos hr) (hb.2 ψ r hr h) s

variable [DecidableEq E]

theorem controlled_raise (e : E) : RowControl (raise e) 1 := by
  constructor
  · intro ψ h s
    rw [raise_apply]
    split
    · exact ⟨0,by simp⟩
    · exact h _
  · intro ψ r hr h s
    rw [raise_apply,one_mul]
    split
    · rwa [norm_zero]
    · exact h _

theorem controlled_lower (e : E) : RowControl (lower e) 1 := by
  constructor
  · intro ψ h s
    rw [lower_apply]
    split
    · exact h _
    · exact ⟨0,by simp⟩
  · intro ψ r hr h s
    rw [lower_apply,one_mul]
    split
    · exact h _
    · rwa [norm_zero]

theorem controlled_pair (e f : E) : RowControl (number e * number f) 1 := by
  have hn (d : E) : RowControl (number d) 1 := by
    rw [← lower_raise]
    simpa only [one_mul] using (controlled_lower d).mul (controlled_raise d) zero_le_one
  simpa only [one_mul] using (hn e).mul (hn f) zero_le_one

theorem controlled_face (e f g : E) : RowControl ((2 : ℂ) • localK e f g) 15 := by
  have q := ((controlled_raise e).add (controlled_raise f)).add (controlled_raise g)
  have d := ((controlled_lower e).add (controlled_lower f)).add (controlled_lower g)
  have p := ((controlled_pair e f).add (controlled_pair f g)).add (controlled_pair g e)
  have bound := (d.mul q (by norm_num)).add (p.add p)
  norm_num at bound
  convert bound using 1
  unfold localK Qdag Q
  module

variable [Fintype F] (P : Patch V E F)

noncomputable def doubled : Op E := (2 : ℂ) • K P

theorem controlled : RowControl (doubled P) (15 * Fintype.card F) := by
  rw [doubled,K,smul_sum]
  constructor
  · intro ψ h s
    choose z hz using fun f => (controlled_face (P.a f) (P.b f) (P.c f)).1 ψ h s
    refine ⟨∑ f, z f,?_⟩
    rw [LinearMap.sum_apply,Finset.sum_apply,Int.cast_sum]
    exact sum_congr rfl fun f _ => hz f
  · intro ψ r hr h s
    rw [LinearMap.sum_apply,Finset.sum_apply]
    apply (norm_sum_le _ _).trans
    have hsum := sum_le_sum (s := univ) (fun f _ =>
      (controlled_face (P.a f) (P.b f) (P.c f)).2 ψ r hr h s)
    apply hsum.trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring

variable [Fintype E]

theorem doubled_bound {z : ℂ} {ψ : State E} (nz : ψ ≠ 0) (eq : doubled P ψ = z • ψ) :
    ‖z‖ ≤ 15 * Fintype.card F := by
  obtain ⟨s,_,hs⟩ := exists_max_image (univ : Finset (Finset E)) (fun t => ‖ψ t‖) univ_nonempty
  have h (t : Finset E) := hs t (mem_univ t)
  have pos : 0 < ‖ψ s‖ := by
    by_contra! bad
    exact nz (funext fun t => norm_le_zero_iff.mp ((h t).trans bad))
  have le := (controlled P).2 ψ _ pos.le h s
  rw [eq,Pi.smul_apply,smul_eq_mul,norm_mul] at le
  exact le_of_mul_le_mul_right le pos

theorem doubled_integer :
    ∃ p : Polynomial ℤ, (doubled P).charpoly = p.map (Int.castRingHom ℂ) := by
  let B := Pi.basisFun ℂ (Finset E)
  have h (t : Finset E) : IntegralState (B t) := by
    intro s
    by_cases e : s = t
    · exact ⟨1,by simp [B,Pi.basisFun_apply,e]⟩
    · exact ⟨0,by simp [B,Pi.basisFun_apply,e]⟩
  choose z hz using fun s t => (controlled P).1 (B t) (h t) s
  let M : Matrix (Finset E) (Finset E) ℤ := Matrix.of z
  have eq : LinearMap.toMatrix B B (doubled P) = M.map (Int.castRingHom ℂ) := by
    ext s t
    rw [LinearMap.toMatrix_apply,Pi.basisFun_repr]
    exact hz s t
  exact ⟨M.charpoly, by rw [← LinearMap.charpoly_toMatrix (doubled P) B,eq,Matrix.charpoly_map]⟩

end Kagome.Projection
