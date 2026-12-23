import Kagome.Projection.Sized
import Kagome.Projection.Bonds
import Kagome.Spin.Tests

/-! Non-vacuity controls with arbitrary exterior spins. One failure is
certain and another has probability zero despite a strictly positive cost. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Projection.Tests
open Kagome.Spin Kagome.Spin.Tests Kagome.Span.Grid Finset

variable {W : Type} [Fintype W] [DecidableEq W] {m n : ℕ}

theorem ket_event (i : Edge m n ↪ W) (w : Finset W) :
    failureMass i (ket w) = failure i w := by
  unfold failureMass
  rw [sum_eq_single_of_mem w (mem_univ _)]
  · simp [ket_at]
  · intro v _ ne
    simp [ket,ne]

theorem positive_ket (hm : 0 < m) (hn : 0 < n)
    (i : Edge m n ↪ W) (w : Finset W) (ne : inside i w ≠ ∅) :
    0 < cost i (ket w) (grid m n) := by
  have sub : slice i (outside i w) (ket w) = ket (inside i w) := by
    funext s
    have e : joinWord i (outside i w) s = w ↔ s = inside i w :=
      ⟨fun h => by rw [← inside_join i (outside i w) s,h],fun h => by rw [h,join_split]⟩
    simp [slice_apply,ket,e]
  apply lt_of_le_of_ne (sum_nonneg (fun _ _ => face_nonneg _ _ _ _))
  intro z
  have h := (embedded_kernel i (grid m n) (ket w)).mp z.symm
  have hs := congrArg (slice i (outside i w)) h
  rw [slice_selected,sub,map_zero,ket_kernel _ (gridRegular hm hn)] at hs
  exact ne hs

variable (i : Edge 1 1 ↪ W) (t : Exterior i)

theorem pair_certain :
    failureMass i (ket (joinWord i t {bottom,middle})) = 1 := by
  rw [ket_event,failure_one,Routable,inside_join,← gridKernel (by decide) (by decide)]
  rintro ⟨φ,h,nz⟩
  exact nz (pair_excluded (J := 1) zero_lt_one φ
    ((energy_zero_iff _ zero_lt_one φ).mpr h))

theorem allowed_costs :
    failureMass i (ket (joinWord i t {bottom})) = 0 ∧
      0 < cost i (ket (joinWord i t {bottom})) (grid 1 1) := by
  constructor
  · rw [ket_event,failure_zero,Routable,inside_join,← gridGround (by decide)
      (by decide) (J := 1) zero_lt_one]
    exact bottom_open zero_lt_one
  · apply positive_ket (by decide) (by decide)
    rw [inside_join]
    exact singleton_ne_empty _

end Kagome.Projection.Tests
