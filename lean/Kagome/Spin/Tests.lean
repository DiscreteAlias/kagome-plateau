import Kagome.Spin.Avoiding

/-! Exact boundary controls. The rectangular grid has two triangles per
cell, three oriented edge types, and all rim spins present. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Spin.Tests
open Finset Kagome.Disk Kagome.Span.Grid

theorem singleton {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (e : Edge m n)
    (A : Vertex m n → Bool) (cross : (grid m n).cross A e) :
    ∃ r, Routing (grid m n) (listed {e}) r ∧
      ∀ i d, (r i).has d → (grid m n).cross A d := by
  let w : ↥({e} : Finset (Edge m n)) → Edge m n := listed {e}
  let a : Assignment (grid m n) w := {
    cut := fun _ => A
    selected := by
      rintro ⟨d,hd⟩
      rw [mem_singleton] at hd
      subst d
      exact cross
    apart := by
      intro i j _ _ _
      exact Subtype.ext ((mem_singleton.mp i.property).trans (mem_singleton.mp j.property).symm) }
  classical
  let D := univ.filter (fun d => ¬(grid m n).cross A d)
  obtain ⟨r,route,miss⟩ := extract_avoiding (D := D) (gridRegular hm hn) a
    (fun _ d hd => (mem_filter.mp hd).2)
  refine ⟨r,route,?_⟩
  intro i d hit
  by_contra bad
  exact miss i d (mem_filter.mpr ⟨mem_univ _,bad⟩) hit

def bottom : Edge 1 1 := hor 0 0
def middle : Edge 1 1 := diag 0 0
def spoke : Edge 2 2 := hor 0 1

theorem bottom_rim : (grid 1 1).rim bottom := by
  unfold Patch.rim ExistsUnique Patch.onFace
  dsimp only
  decide

theorem bottom_open {J : ℝ} (hJ : 0 < J) :
    ∃ ψ, Ground (H (grid 1 1) J) ψ ∧ 0 < Complex.normSq (ψ {bottom}) := by
  obtain ⟨r,hr,_⟩ := singleton (by decide) (by decide) bottom (fun x => decide (x = (0,0)))
    (by unfold Patch.cross; decide)
  exact (gridGround (by decide) (by decide) hJ {bottom}).mpr ⟨r,hr⟩

theorem bottom_uniform {J : ℝ} (hJ : 0 < J) (ψ : State (Edge 1 1))
    (g : Ground (uniformH (grid 1 1) J) ψ) : ψ {bottom} = 0 :=
  ((uniform_ground _ (gridRegular (by decide) (by decide)) hJ _).mp g).2.2
    _ bottom ((on_rim _ _).mpr bottom_rim) (mem_singleton_self _)

theorem not_a_basis_ground {J : ℝ} (hJ : 0 < J) :
    ¬ Ground (H (grid 1 1) J) (ket {bottom}) := by
  rw [ground_iff _ hJ,ket_kernel _ (gridRegular (by decide) (by decide))]
  simp

theorem pair_excluded {J : ℝ} (hJ : 0 < J) (ψ : State (Edge 1 1))
    (h : energy (grid 1 1) J ψ = 0) : ψ {bottom,middle} = 0 := by
  have z := (kernel_iff _ _).mp ((energy_zero_iff _ hJ _).mp h)
  have bad := congrFun (no_pair ((grid 1 1).dab ((0,0),false)) (z ((0,0),false)))
    ({bottom,middle} : Finset (Edge 1 1))
  change number bottom (number middle ψ) {bottom,middle} = 0 at bad
  simpa [number_apply] using bad

/-- A closed six-spoke cut survives the uniform field. -/
theorem spoke_uniform {J : ℝ} (hJ : 0 < J) :
    ∃ ψ, Ground (uniformH (grid 2 2) J) ψ ∧ 0 < Complex.normSq (ψ {spoke}) := by
  let A : Vertex 2 2 → Bool := fun x => decide (x = (1,1))
  obtain ⟨r,hr,all⟩ := singleton (by decide) (by decide) spoke A
    (by unfold Patch.cross; decide)
  have interior : ∀ d : Edge 2 2, (grid 2 2).cross A d → ¬(grid 2 2).rim d := by
    unfold Patch.cross Patch.rim ExistsUnique Patch.onFace
    dsimp only
    decide
  apply (gridUniformGround (by decide) (by decide) hJ {spoke}).mpr
  refine ⟨r,hr,(closed_iff hr).mp ?_⟩
  exact fun i d hd hit => interior d (all i d hit) ((on_rim _ _).mp hd)

end Kagome.Spin.Tests
