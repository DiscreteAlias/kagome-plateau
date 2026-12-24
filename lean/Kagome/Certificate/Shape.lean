import Kagome.Certificate.Compute

/-! Cardinality and adjacency test for the *shape* of a coefficient tree.
A row contains a bit position and the mask of its neighbours. We allow
a missing subtree whenever it contains no eligible completion. -/
set_option autoImplicit false
namespace Kagome.Local29

def schedule : List (Nat × Nat) :=
  [(0,16777250), (1,50331653), (2,33554442), (3,20), (4,40),
   (5,17), (6,2176), (7,67109184), (8,201327232), (9,150996224),
   (10,16779776), (11,1088), (12,402792448), (13,268455936), (14,40960),
   (15,81920), (16,33718272), (17,167841792), (18,8912896), (19,1310720),
   (20,2621440), (21,273678336), (22,346030080), (23,71565312), (24,1539),
   (25,196614), (26,12583296), (27,135936), (28,6303744)]

def emptyNode : Tree → Bool
  | .absent => true
  | _ => false

def tip : Tree → Bool
  | .value _ => true
  | _ => false

/-- For an excluded high branch require absence, even if the value
would have been zero. A low branch keeps the same remaining weight. -/
noncomputable def testShape : List (Nat × Nat) → Tree → Nat → Nat → Bool
  | [], t, _, k => if k == 0 then tip t else emptyNode t
  | (i,adj) :: xs, t, m, k =>
    let l := Tree.casesOn t Tree.absent (fun _ => Tree.absent) (fun l _ => l)
    let r := Tree.casesOn t Tree.absent (fun _ => Tree.absent) (fun _ r => r)
    (!tip t && testShape xs l m k) &&
      (if k == 0 || m.testBit i then emptyNode r else testShape xs r (m ||| adj) (k-1))

end Kagome.Local29
