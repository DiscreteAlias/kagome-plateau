import Kagome.Plateau.Seam
import Kagome.Spin.Operators

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Pauli
open Finset Plateau Projection.Periodic Spin

/-! A reader's independent interface to the plateau theorem.
Use the Pauli matrices directly, check Hermiticity for all real parameters
and quantify over arbitrary competing normalized complex vectors. -/
variable {E : Type} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem sub {A B : Operator E} (a : Hermitian A) (b : Hermitian B) :
    Hermitian (A-B) := by
  have h := a.add (b.scale (-1))
  rw [show A + (((-1:ℝ):ℂ) • B) = A - B by push_cast; module] at h
  exact h

omit [DecidableEq E] in
theorem scaled (r : ℝ) : Hermitian ((r:ℂ) • (1 : Operator E)) :=
  Hermitian.scale (A := (1 : Operator E)) (fun _ _ => rfl) r

omit [DecidableEq E] in
theorem zero : Hermitian (0 : Operator E) := by simpa using (scaled (E:=E) 0)

theorem z (i : E) : Hermitian (spinZ i) := by
  rw [spinZ,same_num]
  have a := scaled (E:=E) (1/2)
  push_cast at a
  exact sub a (number_adjoint i)

theorem hop (i j : E) : Hermitian (Plateau.lower i * Plateau.raise j +
    Plateau.lower j * Plateau.raise i) := by
  intro ψ φ
  change bra ψ (Spin.lower i (Spin.raise j φ) + Spin.lower j (Spin.raise i φ)) =
    bra (Spin.lower i (Spin.raise j ψ) + Spin.lower j (Spin.raise i ψ)) φ
  rw [map_add,bra_add,Spin.adjoint,Spin.adjoint,bra_swap (Spin.lower i _),
    bra_swap (Spin.lower j _),Spin.adjoint,Spin.adjoint,← bra_swap,← bra_swap]
  exact add_comm _ _

theorem pair (i j : E) : Hermitian (bond i j) := by
  have a := (hop i j).scale (1/2)
  have b := sub (scaled (E:=E) (1/4))
    ((Hermitian.add (A:=number i) (B:=number j) (number_adjoint i) (number_adjoint j)).scale (1/2))
  push_cast at a b
  rw [bond_expansion,same_num,same_num]
  exact a.add (b.add (pair_hermitian i j))

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  (u v : T) (J h : ℝ)

theorem periodic_selfadjoint : Hermitian (Plateau.H u v J h) :=
  sub ((Hermitian.sum univ _ fun _ =>
    ((pair _ _).add (pair _ _)).add (pair _ _)).scale J)
    ((Hermitian.sum univ _ z).scale h)

theorem induced_selfadjoint (S : Finset (Spins T)) : Hermitian (openH u v S J h) := by
  have p (i j : Spins T) : Hermitian (keepBond S i j) := by
    unfold keepBond
    split
    · exact pair _ _
    · exact zero
  have q (i : Spins T) : Hermitian (keepZ S i) := by
    unfold keepZ
    split
    · exact z _
    · exact zero
  exact sub ((Hermitian.sum univ _ fun _ =>
    ((p _ _).add (p _ _)).add (p _ _)).scale J)
      ((Hermitian.sum univ _ q).scale h)

noncomputable def totalZ (T : Type) [Fintype T] [DecidableEq T] :=
  ∑ i : Site T, Spin.sz i

noncomputable def heisenberg : Operator (Site T) :=
  (J:ℂ) • (∑ f : Face T, (Spin.exchange ((torus u v).a f) ((torus u v).b f)
    + Spin.exchange ((torus u v).b f) ((torus u v).c f)
    + Spin.exchange ((torus u v).c f) ((torus u v).a f))) - (h:ℂ) • totalZ T

theorem dictionary : heisenberg u v J h = Plateau.H u v J h := by
  rw [heisenberg,totalZ,Plateau.H,same_exchange,same_moment]

/-- Every minimizer of the Pauli Hamiltonian, with no sector constraint.
The output includes an eigenvalue for the full Hamiltonian and the moment. -/
theorem spin_half_plateau (gen : Color.Generated u v) (compat : Color.Compatible u v)
    (sys : SystoleAtLeast u v (100*2^100)) (pos : 0 < J)
    (lo : (3-width)*J < h) (hi : h < 3*J) :
    Hermitian (heisenberg u v J h) ∧
    (∃ ψ, Plateau.Ground (heisenberg u v J h) ψ) ∧
    ∀ ψ : Spin.State (Site T), Spin.mass ψ = 1 →
      (∀ φ, Spin.mass φ = 1 →
        (Spin.bra ψ (heisenberg u v J h ψ)).re ≤
        (Spin.bra φ (heisenberg u v J h φ)).re) →
      Spin.Sector (Fintype.card (Site T) / 9) ψ ∧
      heisenberg u v J h ψ =
        (((Fintype.card (Site T) : ℝ) * (J/6 - 7*h/18) : ℝ) : ℂ) • ψ ∧
      totalZ T ψ = (((7/18:ℝ) * Fintype.card (Site T) : ℝ) : ℂ) • ψ ∧
      (Spin.bra ψ (totalZ T ψ)).re / ((Fintype.card (Site T):ℝ)/2) = 7/9 := by
  rw [dictionary]
  obtain ⟨exists_min,every⟩ := periodic_plateau pos lo hi T u v gen compat sys
  refine ⟨periodic_selfadjoint _ _ _ _,exists_min,fun ψ n best => ?_⟩
  obtain ⟨k,e,m,f,_⟩ := every ψ ⟨n,best⟩
  let p := Color.paint gen compat
  have count : Fintype.card (Site T) = 9 * Color.packing T := spins_eq u p.hue p.east
  have dr : density J h = J/6 - 7*h/18 := by unfold density; ring
  rw [density_formula u p.hue p.east J h,dr] at e
  rw [same_moment] at m
  rw [fraction,same_moment] at f
  exact ⟨by rw [show Fintype.card (Site T) / 9 = Color.packing T by omega]; exact k,
    e,m,f⟩

end Kagome.Pauli
