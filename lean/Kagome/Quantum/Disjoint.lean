import Kagome.Quantum.Embed

/-! Recover the target from the modified word, then recover its coordinates.
At a charged coordinate, erase the old spin to expose a common exterior. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Triangle
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} {p : Paint u v} {y : T} {a b : Hue} {t r : ℕ}
  (g : Root p y t r a b)
variable (c : Word (nfree g))

theorem same_occupied : occupied u v (embed g c) y t = occupied u v g.val y t := by
  ext z
  by_cases h : z ∈ free g
  · obtain ⟨i,rfl⟩ := (free_iff g z).mp h
    have k := (at_free g c i (up_side g i (c i))).mpr rfl
    have m := (old_spec g i).2.2
    have d := up_side g i (c i)
    exact iff_of_true (mem_image.mpr ⟨_,(monitored_iff _ _ _ _).mpr
      ⟨k,d.symm ▸ m⟩,d⟩) (anchor_mem g i).2
  · simp only [occupied,mem_image,monitored_iff]
    constructor
    · rintro ⟨e,⟨he,near⟩,rfl⟩
      exact ⟨e,⟨(at_fixed g c e h).mp he,near⟩,rfl⟩
    · rintro ⟨e,⟨he,near⟩,rfl⟩
      exact ⟨e,⟨(at_fixed g c e h).mpr he,near⟩,rfl⟩

theorem identify {g' : Root p y t r a b} {d : Word (nfree g')}
    (eq : embed g c = embed g' d) : g = g' := by
  have h := meets g
  have k := meets g'
  apply Subtype.ext
  refine group_unique ?_ ?_ h.ne h.left h.right k.left k.right
  · intro e off
    rw [exterior g c e off,exterior g' d e off,eq]
  · rw [← same_occupied g c,← same_occupied g' d,eq]

abbrev Bundle (p : Paint u v) (y : T) (t r : ℕ) (a b : Hue) :=
  Σ s : Root p y t r a b, Word (nfree s)

noncomputable def realize (z : Bundle p y t r a b) := embed z.1 z.2

theorem unique_word : Function.Injective (realize (p := p) (y := y)
    (t := t) (r := r) (a := a) (b := b)) := by
  rintro ⟨g,c⟩ ⟨g',d⟩ h
  have eq := identify g c (g' := g') (d := d) h
  subst g'
  have k : c = d := embed_inj g h
  rw [k]

variable (i : Fin (nfree g))

noncomputable def rest := (embed g c).erase (old g i)

theorem occupied_zero (zero : c i = 0) : old g i ∈ embed g c := by
  rw [at_free g c i (old_spec g i).2.1,zero,setSide,side_zero]

theorem rest_clear (zero : c i = 0) (e : Site T) (loc : up e = anchor g i) :
    e ∉ rest g c i := by
  intro h
  obtain ⟨ne,m⟩ := mem_erase.mp h
  rw [at_free g c i loc,zero,setSide,side_zero] at m
  exact ne m

theorem restore (zero : c i = 0) : insert (old g i) (rest g c i) = embed g c :=
  insert_erase (occupied_zero g c i zero)

theorem swap_other (d : Fin 3) (e : Site T) (h : up e ≠ anchor g i) :
    e ∈ embed g (swapAt i d c) ↔ e ∈ embed g c := by
  by_cases m : up e ∈ free g
  · obtain ⟨j,eq⟩ := (free_iff g _).mp m
    have ne : j ≠ i := fun same => h (eq.symm.trans (congrArg (anchor g) same))
    rw [at_free g _ j eq.symm,at_free g _ j eq.symm]
    have val : swapAt i d c j = c j := if_neg ne
    rw [val]
  · rw [at_fixed g _ _ m,at_fixed g _ _ m]

theorem swap_word (zero : c i = 0) (d : Fin 3) :
    embed g (swapAt i d c) = insert (setSide g i d) (rest g c i) := by
  ext e
  rw [mem_insert]
  by_cases h : up e = anchor g i
  · rw [at_free g _ i h,(swapped i d c).mpr zero,or_iff_left (rest_clear g c i zero _ h)]
  · have ne : e ≠ setSide g i d := fun k => h ((congrArg up k).trans (up_side g i _))
    have no : e ≠ old g i := fun k => h ((congrArg up k).trans (old_spec g i).2.1)
    rw [swap_other g c i d e h,or_iff_right ne,rest,mem_erase,and_iff_right no]

end Kagome.Quantum
