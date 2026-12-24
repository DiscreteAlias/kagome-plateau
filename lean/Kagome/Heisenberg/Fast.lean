import Kagome.Certificate.Compute

/-! A second evaluator for the 29-site contractions. The result is checked
in one large integer modulus. Exactness is proved in Exact.lean from a
separate magnitude bound. There is no machine-word arithmetic. -/
set_option autoImplicit false
namespace Kagome.Isotropic
open Kagome.Local29

def radix : Nat := 18446744073709551616

def encode (a : Int) : Nat :=
  Int.casesOn a (fun n => n) (fun n => Nat.sub 18446744073709551615 (Nat.mod n radix))

abbrev Kernel := Tree → Tree → Nat

def product : Kernel := fun t u =>
  Tree.casesOn t 0 (fun a => Tree.casesOn u 0
    (fun b => Nat.mul (encode a) (encode b)) (fun _ _ => 0)) (fun _ _ => 0)

def matchBoth (k : Kernel) (t u : Tree) : Nat :=
  Tree.casesOn t 0 (fun _ => 0) (fun a b =>
    Tree.casesOn u 0 (fun _ => 0) (fun c d => Nat.add (k a c) (k b d)))

def takeLeft (k : Kernel) (t u : Tree) : Nat :=
  Tree.casesOn t 0 (fun _ => 0) (fun _ b =>
    Tree.casesOn u 0 (fun _ => 0) (fun c _ => k b c))

def takeRight (k : Kernel) (t u : Tree) : Nat :=
  Tree.casesOn t 0 (fun _ => 0) (fun a _ =>
    Tree.casesOn u 0 (fun _ => 0) (fun _ d => k a d))

def takeBoth (k : Kernel) (t u : Tree) : Nat :=
  Tree.casesOn t 0 (fun _ => 0) (fun _ b =>
    Tree.casesOn u 0 (fun _ => 0) (fun _ d => k b d))

def act (o : Gate) : Kernel → Kernel := Gate.casesOn o matchBoth takeLeft takeRight takeBoth

def cross (xs : List Gate) : Kernel := xs.foldr act product

/-- For identical prefixes traverse only one tree. At the first asymmetric
gate the two paths separate, and cross computes their remaining product. -/
def twinFree (k : Tree → Nat) (t : Tree) : Nat :=
  Tree.casesOn t 0 (fun _ => 0) (fun a b => Nat.add (k a) (k b))

def twinBoth (k : Tree → Nat) (t : Tree) : Nat :=
  Tree.casesOn t 0 (fun _ => 0) (fun _ b => k b)

noncomputable def twin : List Gate → Tree → Nat
  | [] => fun t => product t t
  | .free :: xs => twinFree (twin xs)
  | .both :: xs => twinBoth (twin xs)
  | .left :: xs => fun t => takeLeft (cross xs) t t
  | .right :: xs => fun t => takeRight (cross xs) t t

end Kagome.Isotropic
