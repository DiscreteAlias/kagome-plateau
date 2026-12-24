import Kagome.Variational.Add

/-! Extract the incident terms from the full periodic exchange. The
diagonal spin at x is the edge {x+u,x+v}. Each of its two triangles
contributes two bonds and no others. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset Projection.Periodic
open Plateau (Spins Cells first second third)

variable {E T : Type} [DecidableEq E] {i j : E} (Δ : ℝ)

theorem bond_swap (ne : i ≠ j) : bond Δ i j = bond Δ j i := by
  rw [bond,bond,transverse,transverse,xy_identity,xy_identity,other_site ne,
    other_site ne.symm,add_comm (lower j * raise i)]
  unfold sz
  simp only [mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,numbers_commute i j]
  module

noncomputable def touching (e i j : E) : Op E :=
  if i = e ∨ j = e then bond Δ i j else 0

variable [AddCommGroup T] (u v x : T)

def diag (x : T) : Spins T := .inr (.inr x)
def east (x : T) : Spins T := .inl x
def north (x : T) : Spins T := .inr (.inl x)

theorem diag_faces (f : Cells T) :
    (torus u v).onFace f (diag x) ↔ f = (x,false) ∨ f = (x,true) :=
  incidents u v (diag x) f

variable [DecidableEq T]

theorem four_distinct (hu : u ≠ 0) (hv : v ≠ 0) :
    ({east x,north x,east (x+v),north (x+u)} : Finset (Spins T)).card = 4 := by
  simp [east,north,hu,hv]

variable [Fintype T]

/-- Filter each actual periodic bond by incidence before evaluating. -/
theorem star_bonds :
    periodicSum u v (touching Δ (diag x)) =
      (bond Δ (diag x) (east x) + bond Δ (diag x) (north x)) +
      (bond Δ (diag x) (east (x+v)) + bond Δ (diag x) (north (x+u))) := by
  unfold periodicSum
  let active : Finset (Cells T) := {(x,false),(x,true)}
  rw [← sum_subset (subset_univ active)]
  · rw [show active = insert (x,false) {(x,true)} from rfl,sum_insert (by simp),sum_singleton]
    simp only [tri,first,second,third,touching,diag,east,north,
      Bool.false_eq_true,if_false,if_true,Sum.inr.injEq,
      reduceCtorEq,or_true,true_or,or_self,zero_add,add_zero]
    rw [bond_swap Δ (i:=Sum.inl x) (j:=Sum.inr (Sum.inr x)) (by simp),
      bond_swap Δ (i:=Sum.inr (Sum.inl (x+u))) (j:=Sum.inr (Sum.inr x)) (by simp)]
    abel
  · intro f _ out
    have no : ¬ (torus u v).onFace f (diag x) := by
      rw [diag_faces]
      simpa [active] using out
    change ¬ (diag x = first v f ∨ diag x = second u f ∨ diag x = third f) at no
    have l : first v f ≠ diag x := fun e => no (.inl e.symm)
    have m : second u f ≠ diag x := fun e => no (.inr (.inl e.symm))
    have r : third f ≠ diag x := fun e => no (.inr (.inr e.symm))
    simp [tri,touching,l,m,r]

theorem frozen_star {ψ φ : State (Spins T)} (a : Frozen (diag x) ψ) (b : Frozen (diag x) φ) :
    bra ψ (periodicSum u v (touching Δ (diag x)) φ) = ((Δ:ℂ)/2) *
      ((bra ψ (sz (east x) φ) + bra ψ (sz (north x) φ)) +
       (bra ψ (sz (east (x+v)) φ) + bra ψ (sz (north (x+u)) φ))) := by
  rw [star_bonds]
  simp only [LinearMap.add_apply,map_add]
  rw [a.bond_element b (show diag x ≠ east x by simp [diag,east]),
      a.bond_element b (show diag x ≠ north x by simp [diag,north]),
      a.bond_element b (show diag x ≠ east (x+v) by simp [diag,east]),
      a.bond_element b (show diag x ≠ north (x+u) by simp [diag,north])]
  ring

end Kagome.Variational
