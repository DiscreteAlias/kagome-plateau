import Kagome.Certificate.Physical

/-! Published coordinate order and the complete list of incident faces.
All three directed terms of each face are retained with multiplicity. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 10000000
namespace Kagome.Local29
open Variational
open Plateau (Cells first second third)
open Gate

def positions : List Site :=
  [east (0,0), north (0,0), diag (-1,0), east (-1,0), north (0,-1), diag (0,-1),
   east (1,1), north (1,1), diag (0,1), east (0,1), north (1,0), diag (1,0),
   east (-1,2), north (-1,2), diag (-2,2), east (-2,2), north (-1,1), diag (-1,1),
   east (0,3), north (0,3), diag (-1,3), east (-1,3), north (0,2), diag (0,2),
   diag (0,0), east (-1,1), east (0,2), north (0,1), diag (-1,2)]

def triangles : List (Cells Plane) :=
  [((-2,1),true), ((-2,2),false), ((-2,2),true), ((-1,-1),true),
   ((-1,0),false), ((-1,0),true), ((-1,1),false), ((-1,1),true),
   ((-1,2),false), ((-1,2),true), ((-1,3),false), ((-1,3),true),
   ((0,-1),false), ((0,-1),true), ((0,0),false), ((0,0),true),
   ((0,1),false), ((0,1),true), ((0,2),false), ((0,2),true),
   ((0,3),false), ((1,0),false), ((1,0),true), ((1,1),false)]

theorem ordering : positions.Nodup ∧ positions.toFinset = patch29 := by decide +kernel

theorem face_order : triangles.Nodup ∧ triangles.toFinset = faces29 := by decide +kernel

def edgesAt (f : Cells Plane) : List (Site × Site) :=
  let a := first northStep f
  let b := second eastStep f
  let c := third f
  [(a,b),(b,c),(c,a)]

def oriented := triangles.flatMap edgesAt

theorem expand_faces (z : Site → Site → ℤ) :
    ∑ f ∈ faces29, intFace z f = (oriented.map (fun p => z p.1 p.2)).sum := by
  rw [← face_order.2, oriented]
  suffices ∀ fs : List (Cells Plane), fs.Nodup →
      ∑ f ∈ fs.toFinset, intFace z f =
        ((fs.flatMap edgesAt).map (fun p => z p.1 p.2)).sum from this _ face_order.1
  intro fs nd
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨d,h⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using d),ih h]
    simp [edgesAt,intFace,add_assoc]

deriving instance DecidableEq for Gate

abbrev Code := Option (List Gate × List Gate)

def mark (i j : Site) : Code :=
  if i ∈ positions.toFinset ∧ j ∈ positions.toFinset then
    some (positions.map (mode {i} {j}), positions.map (mode {i,j} {i,j}))
  else none

noncomputable def joint (t : Tree) : Code → ℤ × ℤ
  | none => (0,0)
  | some (h,p) => (score h t,score p t)

theorem joint_correct {t : Tree} (ok : Layout positions t) (i j : Site) :
    joint t (mark i j) =
      (swapSum (read positions t) i j,pairSum (read positions t) i j) := by
  simp only [mark, ordering.2]
  split
  · rename_i m
    rw [ok.hop m.1 m.2,ok.pair m.1 m.2]
    rfl
  · rename_i m
    have z := outward (read positions t) (i:=i) (j:=j) (by tauto)
    rw [z.1,z.2]
    rfl

theorem free_sites : positions.map (mode ∅ ∅) = [free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free,free] := by decide +kernel

end Kagome.Local29
