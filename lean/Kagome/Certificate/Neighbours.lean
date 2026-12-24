import Kagome.Certificate.Shape
import Kagome.Certificate.Sites

/-! Connect each bit of the adjacency masks to actual patch bonds. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 40000000
namespace Kagome.Local29
open Variational Finset

def bit (x : Site) := positions.idxOf x
def mask (x : Site) := (schedule.getD (bit x) (0,0)).2
def row (x : Site) := (bit x,mask x)
def adjacent (x y : Site) : Prop := (x,y) ∈ bonds29 ∨ (y,x) ∈ bonds29

theorem row_order : positions.map row = schedule := by decide +kernel

theorem encodes : ∀ x ∈ patch29, ∀ y ∈ patch29,
    (mask x).testBit (bit y) = true ↔ adjacent x y := by
  unfold adjacent
  decide +kernel

theorem irreflexive : ∀ x ∈ patch29, ¬ adjacent x x := by
  unfold adjacent
  decide +kernel

theorem symmetric {x y : Site} (h : adjacent x y) : adjacent y x := h.symm

/-- The number of remaining flips, prohibitions inherited from the prefix,
and independence within the suffix. -/
def eligible (w : Word) (m k : ℕ) : Prop :=
  w.card = k ∧ (∀ y ∈ w, m.testBit (bit y) = false) ∧
    ∀ y ∈ w, ∀ z ∈ w, ¬ adjacent y z

theorem include_site {x : Site} {w : Word} {m k : ℕ} (a : x ∈ patch29)
    (s : w ⊆ patch29) (d : x ∉ w) :
    eligible (insert x w) m k ↔
    (k ≠ 0 ∧ m.testBit (bit x) = false) ∧ eligible w (m ||| mask x) (k-1) := by
  unfold eligible
  simp only [card_insert_of_notMem d,forall_mem_insert,Nat.testBit_or,Bool.or_eq_false_iff]
  constructor
  · rintro ⟨n,⟨f,g⟩,⟨_,p⟩,q⟩
    refine ⟨⟨by omega,f⟩,by omega,fun y e => ⟨g y e,?_⟩,fun y e => (q y e).2⟩
    exact Bool.not_eq_true _ ▸ mt (encodes x a y (s e)).mp (p y e)
  · rintro ⟨⟨n,f⟩,l,g,q⟩
    have p (y : Site) (e : y ∈ w) : ¬ adjacent x y := fun j =>
      (Bool.not_eq_true _).mpr (g y e).2 ((encodes x a y (s e)).mpr j)
    exact ⟨by omega,⟨f,fun y e => (g y e).1⟩,⟨irreflexive x a,p⟩,
      fun y e => ⟨fun j => p y e (symmetric j),q y e⟩⟩

end Kagome.Local29
