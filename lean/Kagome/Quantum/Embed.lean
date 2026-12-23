import Kagome.Quantum.Reserve
import Kagome.Quantum.Modes

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Triangle
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} {p : Paint u v} {y : T} {a b : Hue} {t r : ℕ}
  (g : Root p y t r a b)
  (c : Word (nfree g))

noncomputable def setSide (i : Fin (nfree g)) (d : Fin 3) := side (old g i) d

theorem up_side (i : Fin (nfree g)) (d : Fin 3) : up (setSide g i d) = anchor g i :=
  (side_up _ _).trans (old_spec g i).2.1

theorem free_iff (z : T) : z ∈ free g ↔ ∃ i, anchor g i = z := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := (order g).surjective ⟨z,h⟩
    exact ⟨i,congrArg Subtype.val e⟩
  · rintro ⟨i,rfl⟩
    exact (order g i).property

noncomputable def fixed := g.val.filter (fun e => up e ∉ free g)
noncomputable def embed :=
  fixed g ∪ univ.image (fun i => setSide g i (c i))

theorem at_free (i : Fin (nfree g)) {e : Site T} (loc : up e = anchor g i) :
    e ∈ embed g c ↔ e = setSide g i (c i) := by
  have mem := (free_iff g _).mpr ⟨i,loc.symm⟩
  rw [embed,mem_union,or_iff_right (show e ∉ fixed g from fun h => (mem_filter.mp h).2 mem)]
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have eq := anchor_inj g ((up_side g j _).symm.trans loc)
    rw [eq]
  · rintro rfl
    exact mem_image_of_mem _ (mem_univ _)

theorem at_fixed (e : Site T) (h : up e ∉ free g) : e ∈ embed g c ↔ e ∈ g.val := by
  have no : e ∉ univ.image (fun i => setSide g i (c i)) := by
    intro m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact h ((free_iff g _).mpr ⟨i,(up_side g i _).symm⟩)
  rw [embed,mem_union,or_iff_left no,fixed,mem_filter,and_iff_left h]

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
  rw [h] at m
  exact side_inj _ ((at_free g d i (up_side g i (c i))).mp m)

theorem unchanged (e : Site T)
    (h : ∀ i, anchor g i = up e → c i = 0) : e ∈ g.val ↔ e ∈ embed g c := by
  by_cases m : up e ∈ free g
  · obtain ⟨i,eq⟩ := (free_iff g _).mp m
    rw [← base_word g,at_free g _ i eq.symm,at_free g c i eq.symm,h i eq]
  exact (at_fixed g c e m).symm

theorem exterior : SameExterior u v y t g.val (embed g c) := by
  intro e outside
  exact unchanged g c e fun i hi => (outside (hi ▸ (old_spec g i).2.2)).elim

theorem reserve_fixed : keep g ∈ embed g c :=
  (at_fixed g c _ (notMem_erase _ _)).mpr (keep_spec g).1

theorem remains : Failed p (embed g c) y r := by
  have h := meets g
  exact reserved_failure (by have := h.large; omega) h.wide (exterior g c)
    h.bad h.ne h.left h.right (keep_spec g).2.1 (keep_spec g).1 (reserve_fixed g c)

theorem size_embed : (embed g c).card = (fixed g).card + nfree g := by
  let f := fun i => setSide g i (c i)
  have inj : Function.Injective f := by
    intro i j h
    exact anchor_inj g ((up_side g i _).symm.trans ((congrArg up h).trans (up_side g j _)))
  have dis : Disjoint (fixed g) (univ.image f) := by
    apply disjoint_left.mpr
    intro e old' other
    obtain ⟨i,_,rfl⟩ := mem_image.mp other
    exact (mem_filter.mp old').2 ((free_iff g _).mpr ⟨i,(up_side g i _).symm⟩)
  rw [embed,card_union_of_disjoint dis,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem count_same : (embed g c).card = g.val.card := by
  have h := size_embed g (fun _ => 0)
  rw [base_word] at h
  exact (size_embed g c).trans h.symm

end Kagome.Quantum
