/-! A finite contraction of two binary coefficient tables. Branches read
one site at a time. A missing subtree denotes zero on every continuation.
All arithmetic in the contraction has type Int, with no machine overflow. -/
set_option autoImplicit false
namespace Kagome.Local29

inductive Tree where
  | absent
  | value (a : Int)
  | fork (lo hi : Tree)

inductive Gate where
  | free
  | left
  | right
  | both

abbrev Form := Tree → Tree → Int

def finish : Form
  | .value a, .value d => Int.mul a d
  | _, _ => 0

/-- At free sites sum the two equal choices. A forced site selects a
single pair of branches. Empty subtrees short circuit the sum. -/
def advance (o : Gate) (k : Form) (t u : Tree) : Int :=
  Tree.casesOn t (Int.ofNat 0) (fun _ => Int.ofNat 0) (fun a d =>
    Tree.casesOn u (Int.ofNat 0) (fun _ => Int.ofNat 0) (fun c f =>
      Gate.casesOn o (Int.add (k a c) (k d f)) (k d c) (k a f) (k d f)))

noncomputable def contract (ops : List Gate) : Form := ops.foldr advance finish

noncomputable def score (ops : List Gate) (t : Tree) : Int := contract ops t t

/-- The argument counts the occupied sites already encountered. -/
noncomputable def five : Tree → Nat → Bool
  | .absent, _ => true
  | .value _, n => n == 5
  | .fork a d, n => five a n && five d (n+1)

noncomputable def leafCount : Tree → Nat
  | .absent => 0
  | .value _ => 1
  | .fork a d => leafCount a + leafCount d

end Kagome.Local29
