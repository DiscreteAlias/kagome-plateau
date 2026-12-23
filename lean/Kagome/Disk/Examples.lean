import Kagome.Disk.Witness

/-!
Small, exact tests of the formal statements. The positive examples feed a
constructed symmetric form through the general diagonal-to-routing theorem.
The negative example rules out every routing, regardless of how it was made.
-/

set_option autoImplicit false

namespace Kagome.Disk.Examples

open Kagome.Disk

def triangle : Patch (Fin 3) (Fin 3) Unit where
  src e := e
  dst e := if e = 0 then 1 else if e = 1 then 2 else 0
  a _ := 0
  b _ := 1
  c _ := 2
  ab _ := rfl
  bc _ := rfl
  ca _ := rfl
  dab _ := by decide
  dbc _ := by decide
  dca _ := by decide

theorem singleRegular : Regular triangle := by
  constructor <;> unfold Patch.onFace <;> decide

def oneCut : Assignment triangle (fun _ : Unit => 0) where
  cut _ x := decide (x = 0)
  selected _ := by unfold Patch.cross; decide
  apart _ _ _ _ _ := Subsingleton.elim _ _

theorem singleOpen :
    ∃ p, Route triangle 0 p ∧ triangle.rim (p.node 0) ∧ triangle.rim (p.node p.n)
      ∧ ¬p.closes triangle.link := by
  obtain ⟨r, hr⟩ := routeFromExpansion singleRegular _ (witness oneCut)
    (witnessSymmetric oneCut) (witnessExpansion oneCut) (witnessNonzero oneCut)
  have rt := hr.route ()
  have rim (d : Fin 3) : triangle.rim d := by
    obtain ⟨f, hf⟩ := singleRegular.covered d
    exact ⟨f, hf, fun _ _ => Subsingleton.elim _ _⟩
  exact ⟨r (), rt, rim _, rim _, ((rt.ends 0 (Nat.zero_le _)).mp (rim _)).2⟩

/-- Directed triangles (0,1,2) and (0,1,3) share edge 0. -/
def pair : Patch (Fin 4) (Fin 5) Bool where
  src e := if e = 0 then 0 else if e = 1 ∨ e = 3 then 1 else if e = 2 then 2 else 3
  dst e := if e = 0 then 1 else if e = 1 then 2 else if e = 3 then 3 else 0
  a _ := 0
  b f := if f then 3 else 1
  c f := if f then 4 else 2
  ab := by decide
  bc := by decide
  ca := by decide
  dab := by decide
  dbc := by decide
  dca := by decide

theorem pairRegular : Regular pair := by
  constructor <;> unfold Patch.onFace <;> decide

def word (i : Bool) : Fin 5 := if i then 3 else 1

def twoCuts : Assignment pair word where
  cut i x := decide (x = if i then 3 else 2)
  selected := by unfold Patch.cross; decide
  apart := by unfold Separated Patch.cross; decide

theorem twoRoutes : ∃ r, Routing pair word r :=
  routeFromExpansion pairRegular _ (witness twoCuts) (witnessSymmetric twoCuts)
    (witnessExpansion twoCuts) (witnessNonzero twoCuts)

/-- A single cut through the common edge must use both faces. -/
theorem throughMiddle :
    ∃ p, Route pair 0 p ∧ p.has 2 ∧ p.has 4 := by
  let A := fun x : Fin 4 => decide (x = 0)
  have h0 : pair.cross A 0 := by unfold Patch.cross; decide
  obtain ⟨p, h, _, closed⟩ := routeCut pairRegular h0
  have h2 : pair.join A 0 2 := by unfold Patch.join Patch.cross Patch.link Patch.onFace; decide
  have h4 : pair.join A 0 4 := by unfold Patch.join Patch.cross Patch.link Patch.onFace; decide
  exact ⟨p, h, closed 0 2 h.contains h2, closed 0 4 h.contains h4⟩

theorem impossiblePair :
    ¬∃ r, Routing pair (fun i : Bool => if i then 1 else 2) r := by
  rintro ⟨r, hr⟩
  have h := noPair (i := true) (j := false) (f := false) hr (.inr (.inl rfl)) (.inr (.inr rfl))
  exact Bool.noConfusion h

/-- Six triangular faces around one center. A false edge tag denotes a
spoke, a true one a rim edge. The orientations alternate around the center. -/
def wheel : Patch (Option (Fin 6)) (Bool × Fin 6) (Fin 6) where
  src e := if e.1 then
             some (if e.2.val % 2 = 0 then e.2 else e.2+1)
           else if e.2.val % 2 = 0 then none else some e.2
  dst e := if e.1 then
             some (if e.2.val % 2 = 0 then e.2+1 else e.2)
           else if e.2.val % 2 = 0 then some e.2 else none
  a i := (false, if i.val % 2 = 0 then i else i+1)
  b i := (true, i)
  c i := (false, if i.val % 2 = 0 then i+1 else i)
  ab := by decide
  bc := by decide
  ca := by decide
  dab := by decide
  dbc := by decide
  dca := by decide

theorem wheelRegular : Regular wheel := by
  constructor <;> unfold Patch.onFace <;> decide

def center : Option (Fin 6) → Bool := Option.isNone

theorem sixSpokes :
    ∃ p, Route wheel (false,0) p ∧ p.closes wheel.link ∧
      ∀ e, p.has e ↔ e.1 = false := by
  have h0 : wheel.cross center (false,0) := by unfold Patch.cross; decide
  obtain ⟨p, hp, cross, closed⟩ := routeCut wheelRegular h0
  have inner : ∀ e, wheel.cross center e → e.1 = false := by unfold Patch.cross; decide
  have two : ∀ e, wheel.cross center e → ∃ f g, f ≠ g ∧ wheel.onFace f e ∧ wheel.onFace g e := by
    unfold Patch.cross Patch.onFace
    decide
  have step : ∀ i : Fin 6, wheel.join center (false,i) (false,i+1) := by
    unfold Patch.join Patch.cross Patch.link Patch.onFace
    decide
  refine ⟨p, hp, ?_, ?_⟩
  · by_contra op
    have hr := (hp.ends 0 (Nat.zero_le _)).mpr ⟨.inl rfl, op⟩
    obtain ⟨f,g,ne,hf,hg⟩ := two _ (cross _ ⟨0, Nat.zero_le _, rfl⟩)
    exact ne (hr.unique hf hg)
  · intro e
    refine ⟨fun h => inner _ (cross e h), ?_⟩
    obtain ⟨b,i⟩ := e
    intro hb
    change b = false at hb
    subst b
    have h1 : p.has (false,1) := closed _ _ hp.contains (step 0)
    have h2 : p.has (false,2) := closed _ _ h1 (step 1)
    have h3 : p.has (false,3) := closed _ _ h2 (step 2)
    have h4 : p.has (false,4) := closed _ _ h3 (step 3)
    have h5 : p.has (false,5) := closed _ _ h4 (step 4)
    have cases6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases cases6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp.contains
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

end Kagome.Disk.Examples
