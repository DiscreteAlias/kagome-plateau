import Kagome.Variational.Blocks
import Kagome.Variational.Assembly

/-! Square-period realizations and a regression test at the shared spin on
the 12 by 12 torus. All finite reductions here go through the kernel. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset
open Plateau (Spins Color3)

abbrev Sq (L : ℕ) := ZMod L × ZMod L
def ex (L : ℕ) : Sq L := (1,0)
def ey (L : ℕ) : Sq L := (0,1)

def hue {L : ℕ} (d : 3 ∣ L) : Sq L →+ Color3 where
  toFun x := ZMod.castHom d (ZMod 3) x.1 - ZMod.castHom d (ZMod 3) x.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add]; abel

theorem hue_ex {L : ℕ} (d : 3 ∣ L) : hue d (ex L) = 1 := by
  change ZMod.castHom d (ZMod 3) 1 - ZMod.castHom d (ZMod 3) 0 = 1
  rw [map_zero,map_one,sub_zero]

theorem hue_ey {L : ℕ} (d : 3 ∣ L) : hue d (ey L) = -1 := by
  change ZMod.castHom d (ZMod 3) 0 - ZMod.castHom d (ZMod 3) 1 = -1
  rw [map_zero,map_one,zero_sub]

def left12 := block (ex 12) (ey 12) 0
def right12 := block (ex 12) (ey 12) (2,2)
def mid12 := diag ((1,1) : Sq 12)

set_option maxHeartbeats 1000000 in
theorem layout12 :
    left12.card = 29 ∧ right12.card = 29 ∧
    mid12 ∉ left12 ∪ right12 ∧
    east (1,1) ∈ left12 ∧ north (1,1) ∈ left12 ∧
    east ((1,1) + ey 12) ∈ right12 ∧ north ((1,1) + ex 12) ∈ right12 ∧
    Plateau.source (ex 12) (ey 12) mid12 = (2,1) ∧
    Plateau.target (ex 12) (ey 12) mid12 = (1,2) := by
  decide +kernel

theorem apart12 : Apart (ex 12) (ey 12) left12 right12 := by
  have d : 3 ∣ 12 := by decide
  apply blocks_apart _ _ _ _ (hue d) (hue_ex d) (hue_ey d)
  · simp [hue]
  · decide +kernel

theorem shared12 (Δ h : ℝ) {p r : State (Spins (Sq 12))}
    (a : On left12 p) (b : On right12 r) (np : mass p = 1) (nr : mass r = 1) :
    Frozen mid12 (join left12 p r) ∧
    cost (ex 12) (ey 12) Δ h (join left12 p r) =
      cost (ex 12) (ey 12) Δ h p + cost (ex 12) (ey 12) Δ h r :=
  ⟨(join_on a b).frozen layout12.2.2.1, cost_join Δ h apart12 a b np nr⟩

/-- Actual operator countercheck. At Δ = 1, omitting the fourth bond
reduces the vacuum exchange expectation by exactly 1/4. -/
theorem missing_bond12 :
    let ψ := ket (∅ : Finset (Spins (Sq 12)))
    let all := periodicSum (ex 12) (ey 12) (touching 1 mid12)
    let three := bond 1 mid12 (east (1,1)) + bond 1 mid12 (north (1,1)) +
      bond 1 mid12 (east ((1,1) + ey 12))
    bra ψ (all ψ) - bra ψ (three ψ) = (1/4:ℂ) := by
  dsimp only
  let t : Sq 12 := (1,1)
  have a : Frozen (diag t) (ket ∅) := vacuum_on.frozen (notMem_empty _)
  have b : Frozen (north (t+ex 12)) (ket ∅) := vacuum_on.frozen (notMem_empty _)
  unfold mid12
  rw [star_bonds]
  simp only [LinearMap.add_apply,map_add]
  have e := a.bond_element a (show diag t ≠ north (t+ex 12) by simp [diag,north]) 1
  rw [b.field,ket_mass] at e
  rw [e]
  push_cast
  ring

end Kagome.Variational
