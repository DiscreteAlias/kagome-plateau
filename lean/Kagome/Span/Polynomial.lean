import Kagome.Span.Graph
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Public statement for Mathlib homogeneous multivariate polynomials.
The ambient coordinate functions are restricted to the zero-sum terminal space. -/
set_option autoImplicit false
namespace Kagome.Span
open Finset

variable {V : Type} {m n : ℕ} {p q : Func V}

theorem Hom.times (hp : Hom n p) (hq : Hom m q) :
    Hom (n+m) (fun z => p z * q z) := by
  induction hp with
  | zero n => simp; exact Hom.zero _
  | const a => simpa only [Nat.zero_add] using hq.scale a
  | add _ _ i j => simpa only [add_mul] using i.add j
  | @mul k f l _ ih =>
    rw [Nat.succ_add]
    simpa only [mul_assoc] using Hom.mul l ih

theorem monomialHom (d : V →₀ ℕ) :
    Hom d.degree (fun z => d.prod (fun i a => z i ^ a)) := by
  have h (s : Finset V) :
      Hom (∑ i ∈ s, d i) (fun z => ∏ i ∈ s, z i ^ d i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty,prod_empty]; exact Hom.const 1
    | insert i s hi ih =>
      have pw (a : ℕ) : Hom a (fun z : Vec V => z i ^ a) := by
        induction a with
        | zero => simpa using (Hom.const (X := V) 1)
        | succ a k =>
          simp only [pow_succ']
          exact Hom.mul (LinearMap.proj i) k
      simp only [sum_insert hi, prod_insert hi]
      exact (pw (d i)).times ih
  exact h d.support

theorem fromMv {P : MvPolynomial V ℂ} (hp : P.IsHomogeneous n) :
    Hom n (fun z => MvPolynomial.eval z P) := by
  have eq : (fun z => MvPolynomial.eval z P) =
      fun z => ∑ d ∈ P.support, MvPolynomial.coeff d P * d.prod (fun i a => z i ^ a) := by
    funext z
    exact (congrArg (MvPolynomial.eval z) P.as_sum).trans (by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun _ _ => MvPolynomial.eval_monomial))
  rw [eq]
  apply homSum P.support (fun d z => MvPolynomial.coeff d P * d.prod (fun i a => z i ^ a))
  intro d hd
  have deg : d.degree = n := by
    by_contra bad
    exact (MvPolynomial.mem_support_iff.mp hd) (hp.coeff_eq_zero bad)
  rw [← deg]
  exact (monomialHom d).scale _

/-- Substitute the line z + t d as a polynomial in the indeterminate X. -/
noncomputable def onLine (P : MvPolynomial V ℂ) (z d : Vec V) : Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (z i) +
    Polynomial.X * Polynomial.C (d i)) P

theorem evalLine (P : MvPolynomial V ℂ) (z d : Vec V) (t : ℂ) :
    (onLine P z d).eval t = MvPolynomial.eval (z + t • d) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [onLine]
  | add p q a b => simp only [onLine,map_add,Polynomial.eval_add] at *; rw [a,b]
  | mul_X p i a =>
    simp only [onLine,map_mul,Polynomial.eval_mul] at a ⊢
    rw [a]
    simp only [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]

variable [Fintype V] [DecidableEq V] {r : V → V → Prop}

/-- General cut-product spanning. No cut expansion, basis, or inductive
hypothesis is supplied by the caller. Distances count steps of shortest walks. -/
theorem polynomialSpanning (sym : ∀ u v, r u v → r v u) (conn : Connected r)
    (D : Finset V) (P : MvPolynomial V ℂ) (hp : P.IsHomogeneous n)
    (bound : ∀ u ∈ D, ∀ v ∈ D, ∀ z, Zone D z →
      (onLine P z (diff u v)).natDegree ≤ distance conn u v) :
    ∃ q, Nonempty (Formula r (Fin n) q) ∧ ∀ z, Zone D z → MvPolynomial.eval z P = q z := by
  apply graphSpanning sym conn D (fromMv hp)
  exact fun u hu v hv z hz => ⟨_, bound u hu v hv z hz, evalLine P z (diff u v)⟩

end Kagome.Span
