import Kagome.Variational.Square
import Kagome.Variational.Packing

/-! Tiling on every even color-compatible side. The four offsets represent
the four parity classes. For odd sides the one-block comparison suffices. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Finset
open Plateau (Spins cellsOf)

variable {L : ℕ}

theorem four_centers (big : 4 ≤ L) (x : Sq L) :
    (centers (ex L) (ey L) x).card = 4 := by
  let a := stepA (ex L) (ey L)
  let b := stepB (ex L) (ey L)
  have d (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) (ne : i ≠ j) :
      x.2 + (i : ZMod L) ≠ x.2 + (j : ZMod L) := by
    intro eq
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (add_left_cancel eq)
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    exact ne h
  have a0 : x.2 = x.2 + ((0:ℕ):ZMod L) := by simp
  have a1 : (x+a).2 = x.2 + ((1:ℕ):ZMod L) := by simp [a,stepA,ex,ey]
  have a2 : (x+b).2 = x.2 + ((2:ℕ):ZMod L) := by norm_num [b,stepB,ex,ey]
  have a3 : (x+a+b).2 = x.2 + ((3:ℕ):ZMod L) := by
    simp [a,b,stepA,stepB,ex,ey]; ring
  have ne01 : x ≠ x+a := fun e => d 0 1 (by decide) (by decide) (by decide)
    (a0.symm.trans ((congrArg Prod.snd e).trans a1))
  have ne02 : x ≠ x+b := fun e => d 0 2 (by decide) (by decide) (by decide)
    (a0.symm.trans ((congrArg Prod.snd e).trans a2))
  have ne03 : x ≠ x+a+b := fun e => d 0 3 (by decide) (by decide) (by decide)
    (a0.symm.trans ((congrArg Prod.snd e).trans a3))
  have ne12 : x+a ≠ x+b := fun e => d 1 2 (by decide) (by decide) (by decide)
    (a1.symm.trans ((congrArg Prod.snd e).trans a2))
  have ne13 : x+a ≠ x+a+b := fun e => d 1 3 (by decide) (by decide) (by decide)
    (a1.symm.trans ((congrArg Prod.snd e).trans a3))
  have ne23 : x+b ≠ x+a+b := fun e => d 2 3 (by decide) (by decide) (by decide)
    (a2.symm.trans ((congrArg Prod.snd e).trans a3))
  change ({x,x+a,x+b,x+a+b} : Finset (Sq L)).card = 4
  rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton,ne01,ne02,ne03,or_self,
        not_false_eq_true]),
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton,ne12,ne13,or_self,
        not_false_eq_true]),card_insert_of_notMem (by simpa only [mem_singleton] using ne23),
      card_singleton]

def parity (even : 2 ∣ L) : Sq L →+ Sq 2 where
  toFun p := (ZMod.castHom even (ZMod 2) p.1,ZMod.castHom even (ZMod 2) p.2)
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,map_add]; rfl

def offsets (L : ℕ) := centers (ex L) (ey L) 0

theorem all_parities (even : 2 ∣ L) :
    (offsets L).image (parity even) = univ := by
  have e : parity even (ex L) = ex 2 := by
    change (ZMod.castHom even (ZMod 2) 1,ZMod.castHom even (ZMod 2) 0) = _
    rw [map_one,map_zero]; rfl
  have f : parity even (ey L) = ey 2 := by
    change (ZMod.castHom even (ZMod 2) 0,ZMod.castHom even (ZMod 2) 1) = _
    rw [map_one,map_zero]; rfl
  simp only [offsets,centers,stepA,stepB,image_insert,image_singleton,map_zero,
    map_add,map_sub,e,f]
  decide +kernel

theorem translate (x y : Sq L) :
    y ∈ centers (ex L) (ey L) x ↔ y - x ∈ offsets L := by
  simp only [offsets,centers,mem_insert,mem_singleton,zero_add,sub_eq_iff_eq_add]
  rw [add_comm (stepA _ _) x,add_comm (stepB _ _) x,
    add_comm (stepA _ _ + stepB _ _) x,add_assoc]

variable [NeZero L] (d : 3 ∣ L) (even : 2 ∣ L)

def anchors : Finset (Sq L) := (cellsOf (hue d) 0).filter (fun x => parity even x = 0)

theorem anchor_color (x : Sq L) (m : x ∈ anchors d even) : hue d x = 0 :=
  (mem_filter.mp (mem_filter.mp m).1).2

theorem packing_disjoint (big : 4 ≤ L) (x : Sq L) (hx : x ∈ anchors d even)
    (y : Sq L) (hy : y ∈ anchors d even) (ne : x ≠ y) :
    Disjoint (centers (ex L) (ey L) x) (centers (ex L) (ey L) y) := by
  have inj : Set.InjOn (parity even) (offsets L) := by
    apply card_image_iff.mp
    rw [all_parities,card_univ,offsets,four_centers big]
    decide
  apply disjoint_left.mpr
  intro p px py
  have e : parity even (p-x) = parity even (p-y) := by
    rw [map_sub,map_sub,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  exact ne (sub_right_injective (inj ((translate _ _).mp px) ((translate _ _).mp py) e))

theorem tile : (anchors d even).biUnion (centers (ex L) (ey L)) = cellsOf (hue d) 0 := by
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,m⟩ := mem_biUnion.mp h
    exact mem_filter.mpr ⟨mem_univ _,(centers_color _ _ x (hue d) (hue_ex d)
      (hue_ey d) y m).trans (anchor_color d even x hx)⟩
  · intro m
    obtain ⟨z,hz,e⟩ := mem_image.mp (show parity even y ∈ (offsets L).image (parity even)
      by rw [all_parities]; exact mem_univ _)
    have c : hue d z = 0 :=
      (centers_color _ _ 0 (hue d) (hue_ex d) (hue_ey d) z hz).trans (map_zero _)
    refine mem_biUnion.mpr ⟨y-z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,?_⟩
    · rw [map_sub,c,(mem_filter.mp m).2,sub_zero]
    · rw [map_sub,e,sub_self]
    · rw [translate,sub_sub_cancel]
      exact hz

theorem tile_count (big : 4 ≤ L) :
    Fintype.card (Spins (Sq L)) = 36 * (anchors d even).card := by
  have a := Plateau.spin_count (ex L) (hue d) (hue_ex d) 0
  rw [← tile d even,card_biUnion (show (anchors d even).toSet.PairwiseDisjoint
    (centers (ex L) (ey L)) from fun x hx y hy => packing_disjoint d even big x hx y hy),
    sum_congr rfl (g:=fun _ => 4) (fun x _ => four_centers big x),
    sum_const,smul_eq_mul] at a
  omega

end Kagome.Variational
