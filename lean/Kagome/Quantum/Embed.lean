import Kagome.Quantum.Reserve
import Kagome.Quantum.Modes

/-! Vary one spin on each free triangle with the exterior fixed.
Every word in the group preserves the sector and the large failure. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Triangle
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} {p : Paint u v} {y : T} {a b : Hue} {t r : ℕ}
  (g : Root p y t r a b)

noncomputable def setSide (i : Fin (nfree g)) (c : Fin 3) := side (old g i) c

theorem up_side (i : Fin (nfree g)) (c : Fin 3) :
    up (setSide g i c) = anchor g i := (side_up _ _).trans (old_spec g i).2.1

theorem free_iff (z : T) : z ∈ free g ↔ ∃ i, anchor g i = z := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (order g).surjective ⟨z,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (order g i).property

noncomputable def fixed := g.val.filter (fun e => up e ∉ free g)
noncomputable def embed (c : Word (nfree g)) :=
  fixed g ∪ univ.image (fun i => setSide g i (c i))

variable (c : Word (nfree g))

theorem at_free (i : Fin (nfree g)) {e : Site T} (loc : up e = anchor g i) :
    e ∈ embed g c ↔ e = setSide g i (c i) := by
  constructor
  · intro h
    rcases mem_union.mp h with bad|good
    · exact ((mem_filter.mp bad).2 ((free_iff g _).mpr ⟨i,loc.symm⟩)).elim
    obtain ⟨j,_,eq⟩ := mem_image.mp good
    have ji := anchor_inj g ((up_side g j _).symm.trans ((congrArg up eq).trans loc))
    subst j
    exact eq.symm
  · intro eq
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)

theorem at_fixed (e : Site T) (h : up e ∉ free g) :
    e ∈ embed g c ↔ e ∈ g.val := by
  constructor
  · intro k
    rcases mem_union.mp k with m|m
    · exact (mem_filter.mp m).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact (h ((free_iff g _).mpr ⟨j,(up_side g j _).symm⟩)).elim
  · exact fun m => mem_union_left _ (mem_filter.mpr ⟨m,h⟩)

theorem base_word : embed g (fun _ => 0) = g.val := by
  ext e
  by_cases h : up e ∈ free g
  · obtain ⟨i,loc⟩ := (free_iff g _).mp h
    rw [at_free g _ i loc.symm,setSide,side_zero]
    exact ⟨fun eq => eq.symm ▸ (old_spec g i).1,fun m => only_old g i m loc.symm⟩
  · exact at_fixed g _ e h

theorem embed_inj : Function.Injective (embed g) := by
  intro c d h
  funext i
  have m := (at_free g c i (up_side g i (c i))).mpr rfl
  rw [h,at_free g d i (up_side g i _)] at m
  exact side_inj _ m

theorem unchanged (e : Site T)
    (h : ∀ i, anchor g i = up e → c i = 0) :
    e ∈ embed g c ↔ e ∈ g.val := by
  by_cases m : up e ∈ free g
  · obtain ⟨i,hi⟩ := (free_iff g _).mp m
    conv_rhs => rw [← base_word g]
    rw [at_free g c i hi.symm,at_free g _ i hi.symm,h i hi]
  · exact at_fixed g c e m

theorem exterior : SameExterior u v y t g.val (embed g c) := by
  intro e off
  exact (unchanged g c e (fun i eq => (off (eq ▸ (old_spec g i).2.2)).elim)).symm

theorem reserve_fixed : keep g ∈ embed g c :=
  (at_fixed g c _ (notMem_erase _ _)).mpr (keep_spec g).1

theorem remains : Failed p (embed g c) y r := by
  have h := meets g
  exact reserved_failure (by have := h.large; omega) h.wide (exterior g c)
    h.bad h.ne h.left h.right (keep_spec g).2.1 (keep_spec g).1 (reserve_fixed g c)

theorem count_same : (embed g c).card = g.val.card := by
  have all (d : Word (nfree g)) : (embed g d).card = (fixed g).card + nfree g := by
    have dis : Disjoint (fixed g) (univ.image (fun i => setSide g i (d i))) := by
      refine disjoint_left.mpr ?_
      intro e he h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp he).2 ((free_iff g _).mpr ⟨i,(up_side g i _).symm⟩)
    have inj : Function.Injective (fun i => setSide g i (d i)) := by
      intro i j eq
      exact anchor_inj g ((up_side g i _).symm.trans ((congrArg up eq).trans (up_side g j _)))
    rw [embed,card_union_of_disjoint dis,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  exact (all c).trans ((all (fun _ => 0)).symm.trans (congrArg card (base_word g)))

end Kagome.Quantum
