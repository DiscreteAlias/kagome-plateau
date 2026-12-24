import Kagome.Variational.Plane
import Kagome.Variational.Lift

/-! Arbitrary translated embeddings, including clusters straddling the
periodic seam. Only the patch and its first neighbours need an injection. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Finset Projection.Periodic
open Plateau (Spins Cells first second third)

variable {L : ℕ} (x : Sq L)

def reducePoint (L : ℕ) : Plane →+ Sq L where
  toFun z := (z.1,z.2)
  map_zero' := by simp
  map_add' a b := by simp

def point (z : Plane) : Sq L := x + reducePoint L z
def siteMap : Spins Plane → Spins (Sq L)
  | .inl z => east (point x z)
  | .inr (.inl z) => north (point x z)
  | .inr (.inr z) => diag (point x z)
def faceMap (f : Cells Plane) : Cells (Sq L) := (point x f.1,f.2)

theorem reduce_e : reducePoint L eastStep = ex L := by
  change reducePoint L eastStep = ((1,0) : Sq L)
  simp [reducePoint,eastStep]
theorem reduce_n : reducePoint L northStep = ey L := by
  change reducePoint L northStep = ((0,1) : Sq L)
  simp [reducePoint,northStep]

theorem short_coord (big : 9 ≤ L) {a b : ℤ} (lo : -3 ≤ a) (hi : a ≤ 5)
    (lo' : -3 ≤ b) (hi' : b ≤ 5) (e : (a : ZMod L) = (b : ZMod L)) : a = b := by
  have r : ((a+3:ℤ) : ZMod L) = ((b+3:ℤ) : ZMod L) := by push_cast; rw [e]
  have h := (ZMod.intCast_eq_intCast_iff' _ _ _).mp r
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

theorem point_inj (big : 9 ≤ L) {p q : Plane} (a : InBox p) (b : InBox q)
    (e : point x p = point x q) : p = q := by
  unfold InBox at a b
  have z : reducePoint L p = reducePoint L q := add_left_cancel e
  apply Prod.ext
  · exact short_coord big (by omega) (by omega) (by omega) (by omega) (congrArg Prod.fst z)
  · exact short_coord big (by omega) (by omega) (by omega) (by omega) (congrArg Prod.snd z)

theorem site_inj (big : 9 ≤ L) : Set.InjOn (siteMap x) halo := by
  intro i a j b e
  have hi := chart_box.2 i a
  have hj := chart_box.2 j b
  rcases i with p|p|p <;> rcases j with q|q|q <;>
    simp only [siteMap,east,north,diag,reduceCtorEq,Sum.inl.injEq,Sum.inr.injEq] at e
  all_goals have h : p = q := point_inj x big hi hj e
            rw [h]

theorem patch_inj (big : 9 ≤ L) : Set.InjOn (siteMap x) patch29 :=
  fun _ m _ n => site_inj x big (patch_in_halo m) (patch_in_halo n)

theorem face_inj (big : 9 ≤ L) : Set.InjOn (faceMap x) faces29 := by
  intro i a j b e
  exact Prod.ext (point_inj x big (chart_box.1 i a) (chart_box.1 j b)
    (congrArg Prod.fst e)) (congrArg (fun f : Cells (Sq L) => f.2) e)

theorem chart_image : patch29.image (siteMap x) = block (ex L) (ey L) x := by
  simp only [patch29,block,centers,biUnion_insert,singleton_biUnion,ringSites,bridges,
    image_union,image_insert,image_singleton,stepA,stepB,east,north,diag,siteMap,point,
    map_add,map_sub,map_zero,reduce_e,reduce_n,add_zero,zero_add,← add_assoc,← add_sub_assoc]

theorem block_card (big : 9 ≤ L) : (block (ex L) (ey L) x).card = 29 := by
  rw [← chart_image,card_image_iff.mpr (patch_inj x big),chart_counts.1]

theorem map_triangle (f : Cells Plane) :
    first (ey L) (faceMap x f) = siteMap x (first northStep f) ∧
    second (ex L) (faceMap x f) = siteMap x (second eastStep f) ∧
    third (faceMap x f) = siteMap x (third f) := by
  rcases f with ⟨p,b⟩
  cases b <;> simp [first,second,third,faceMap,siteMap,east,north,diag,point,
    map_add,reduce_e,reduce_n,add_assoc]

theorem map_incident (i : Spins Plane) :
    faceMap x (up i,false) = (up (siteMap x i),false) ∧
    faceMap x (down eastStep northStep i,true) = (down (ex L) (ey L) (siteMap x i),true) := by
  rcases i with p|p|p <;> simp [faceMap,up,down,siteMap,point,east,north,diag,
    map_sub,reduce_e,reduce_n,add_sub_assoc]

theorem hits_chart {f : Cells (Sq L)} {i : Spins (Sq L)} (m : i ∈ patch29.image (siteMap x))
    (h : (torus (ex L) (ey L)).onFace f i) : f ∈ faces29.image (faceMap x) := by
  obtain ⟨j,mj,rfl⟩ := mem_image.mp m
  rcases (incidents _ _ _ _).mp h with rfl | rfl
  · exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨j,mj,mem_insert_self _ _⟩,(map_incident x j).1⟩
  · exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨j,mj,mem_insert_of_mem (mem_singleton_self _)⟩,
      (map_incident x j).2⟩

end Kagome.Variational
