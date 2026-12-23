import Kagome.Variational.XXZ
import Kagome.Projection.Bonds

/-! Additivity above the polarized reference. Distinct factors must have
no common active site and no bond connecting active sites. They may use
the same frozen neighbours, and their own states can be entangled. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset Projection.Periodic
open Plateau (Spins Cells first second third form form_add form_sum form_smul)

variable {E : Type} [DecidableEq E] [Fintype E] {S U : Finset E} {ψ φ : State E}

/-- Unnormalized form, useful for integer inputs. -/
def Factors (S : Finset E) (ψ φ : State E) (A : Op E) : Prop :=
  form A (join S ψ φ) = form A ψ * mass φ + form A φ * mass ψ

theorem from_element {A : Op E}
    (el : bra (join S ψ φ) (A (join S ψ φ)) =
      bra ψ (A ψ) * mass φ + bra φ (A φ) * mass ψ) : Factors S ψ φ A := by
  have r := congrArg Complex.re el
  rw [Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.ofReal_im,mul_zero,mul_zero,sub_zero,sub_zero] at r
  exact r

theorem Factors.add {A B : Op E} (a : Factors S ψ φ A) (b : Factors S ψ φ B) :
    Factors S ψ φ (A+B) := by
  unfold Factors at *
  simp only [form_add,a,b]
  ring

theorem Factors.scale {A : Op E} (a : Factors S ψ φ A) (r : ℝ) :
    Factors S ψ φ ((r:ℂ) • A) := by
  unfold Factors at *
  simp only [form_smul,a]
  ring

theorem Factors.sum {I : Type} [Fintype I] {A : I → Op E}
    (a : ∀ i, Factors S ψ φ (A i)) : Factors S ψ φ (∑ i, A i) := by
  unfold Factors at *
  simp only [form_sum,a,sum_add_distrib,sum_mul]

variable {T : Type} [AddCommGroup T] {u v : T}
  {X Y : Finset (Spins T)} {p r : State (Spins T)}

/-- A face can meet at most one of the two supports. Use i = j to
exclude a common active site. Frozen neighbours are unrestricted. -/
def Apart (u v : T) (X Y : Finset (Spins T)) : Prop :=
  ∀ f i j, (torus u v).onFace f i → (torus u v).onFace f j → i ∈ X → j ∈ Y → False

theorem Apart.disjoint (d : Apart u v X Y) : Disjoint X Y := by
  apply disjoint_left.mpr
  intro i hx hy
  have m := (incidents u v i (up i,false)).mpr (.inl rfl)
  exact d _ _ _ m m hx hy

theorem Apart.pair (d : Apart u v X Y) {f : Cells T} {i j : Spins T}
    (mi : (torus u v).onFace f i) (mj : (torus u v).onFace f j) :
    (i ∉ X ∧ j ∉ X) ∨ (i ∉ Y ∧ j ∉ Y) := by
  by_cases hi : i ∈ X
  · exact .inr ⟨d _ _ _ mi mi hi,d _ _ _ mi mj hi⟩
  by_cases hj : j ∈ X
  · exact .inr ⟨d _ _ _ mj mi hj,d _ _ _ mj mj hj⟩
  exact .inl ⟨hi,hj⟩

variable [DecidableEq T] [Fintype T] (Δ h : ℝ)

theorem relative_factors (d : Apart u v X Y) (a : On X p) (b : On Y r) :
    Factors X p r (relative u v Δ h) := by
  unfold relative periodicSum flips
  apply Factors.add
  · apply Factors.sum
    intro f
    have m : (torus u v).onFace f (first v f) := .inl rfl
    have n : (torus u v).onFace f (second u f) := .inr (.inl rfl)
    have l : (torus u v).onFace f (third f) := .inr (.inr rfl)
    obtain ⟨ij,jk,ki⟩ := Plateau.all_different u v f
    exact ((from_element (interaction_join d.disjoint a b (d.pair m n) ij Δ)).add
      (from_element (interaction_join d.disjoint a b (d.pair n l) jk Δ))).add
      (from_element (interaction_join d.disjoint a b (d.pair l m) ki Δ))
  · exact (Factors.sum (A:=number) fun i => from_element (number_join d.disjoint a b i)).scale _

theorem cost_join (d : Apart u v X Y) (a : On X p) (b : On Y r)
    (np : mass p = 1) (nr : mass r = 1) :
    cost u v Δ h (join X p r) = cost u v Δ h p + cost u v Δ h r := by
  have e := relative_factors Δ h d a b
  unfold Factors at e
  rw [np,nr,mul_one,mul_one] at e
  exact e

theorem energy_join (d : Apart u v X Y) (a : On X p) (b : On Y r)
    (np : mass p = 1) (nr : mass r = 1) :
    form (xxz u v Δ h) (join X p r) =
      form (xxz u v Δ h) p + form (xxz u v Δ h) r - polarized T Δ h := by
  rw [xxz_form,xxz_form,xxz_form,cost_join Δ h d a b np nr,mass_join d.disjoint a b,np,nr]
  ring

end Kagome.Variational
