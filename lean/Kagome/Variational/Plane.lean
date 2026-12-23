import Kagome.Variational.Square

/-! One fixed chart in integer coordinates. Every triangle meeting the
29 sites is retained, including the outward bonds to frozen sites. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Finset Projection.Periodic
open Plateau (Spins Cells first second third)

abbrev Plane := ℤ × ℤ
def eastStep : Plane := (1,0)
def northStep : Plane := (0,1)
def patch29 := block eastStep northStep 0
def faces29 : Finset (Cells Plane) :=
  patch29.biUnion (fun i => {(up i,false),(down eastStep northStep i,true)})

def halo : Finset (Spins Plane) := faces29.biUnion
  (fun f => {first northStep f,second eastStep f,third f})

def localBonds (f : Cells Plane) : Finset (Spins Plane × Spins Plane) :=
  {(first northStep f,second eastStep f),(second eastStep f,third f),(third f,first northStep f)}

def bonds29 := faces29.biUnion localBonds
def inside29 := bonds29.filter (fun b => b.1 ∈ patch29 ∧ b.2 ∈ patch29)
def outward29 := bonds29.filter (fun b => (b.1 ∈ patch29) ≠ (b.2 ∈ patch29))

theorem mem_faces {f : Cells Plane} :
    f ∈ faces29 ↔ ∃ i ∈ patch29, (torus eastStep northStep).onFace f i := by
  simp only [faces29,mem_biUnion,mem_insert,mem_singleton,incidents]

theorem patch_in_halo : patch29 ⊆ halo := by
  intro i m
  let f : Cells Plane := (up i,false)
  have a := (incidents eastStep northStep i f).mpr (.inl rfl)
  refine mem_biUnion.mpr ⟨f,mem_faces.mpr ⟨i,m,a⟩,?_⟩
  simp only [mem_insert,mem_singleton]
  exact a

def InBox (z : Plane) := -3 ≤ z.1 ∧ z.1 ≤ 3 ∧ -3 ≤ z.2 ∧ z.2 ≤ 5

set_option maxHeartbeats 2000000 in
theorem chart_box : (∀ f ∈ faces29, InBox f.1) ∧ (∀ i ∈ halo, InBox (up i)) := by
  unfold InBox
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chart_counts :
    patch29.card = 29 ∧ faces29.card = 24 ∧ (halo \ patch29).card = 14 ∧
    bonds29.card = 72 ∧ inside29.card = 44 ∧ outward29.card = 28 := by
  decide +kernel

end Kagome.Variational
