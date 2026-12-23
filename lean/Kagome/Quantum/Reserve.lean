import Kagome.Color.Reserve
import Kagome.Triangle

/-! For each physical target word reserve one occupied up triangle.
The other occupied triangles give both a linear supply and a volume bound. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Triangle

/-- One ordered pair is kept fixed throughout a sum over centers. -/
structure Meets {T : Type} [AddCommGroup T] {u v : T} (p : Paint u v)
    (y : T) (t r : ℕ) (a b : Hue) (w : Finset (Site T)) : Prop where
  large : 48 ≤ t
  wide : t/4 ≤ r
  bad : Failed p w y r
  ne : a ≠ b
  left : PassBall p w a y (t/2)
  right : PassBall p w b y (t/2)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} {p : Paint u v} {y : T} {a b : Hue} {t r : ℕ}

noncomputable def targets (p : Paint u v) (y : T) (t r : ℕ) (a b : Hue) :=
  marked (Meets p y t r a b)

abbrev Root (p : Paint u v) (y : T) (t r : ℕ) (a b : Hue) :=
  ↥(targets p y t r a b)

variable (g : Root p y t r a b)

omit [DecidableEq T] in
theorem meets : Meets p y t r a b g.val := (mem_marked _ _).mp g.property

theorem can_keep :
    ∃ e ∈ g.val, Within u v y (t/4) (up e) ∧
      t ≤ 48 * ((occupied u v g.val y t).erase (up e)).card := by
  have h := meets g
  exact reserve_exists h.large ⟨h.bad,a,b,h.ne,h.left,h.right⟩

noncomputable def keep := Classical.choose (can_keep g)

noncomputable def free := (occupied u v g.val y t).erase (up (keep g))
noncomputable def nfree := (free g).card

theorem keep_spec : keep g ∈ g.val ∧ Within u v y (t/4) (up (keep g)) ∧ t ≤ 48 * nfree g :=
  Classical.choose_spec (can_keep g)

theorem sufficient : 0 < nfree g ∧ t ≤ 48 * nfree g := by
  have := (keep_spec g).2.2
  have := (meets g).large
  omega

theorem supply_volume :
    (ball u v 0 (t/8)).card ≤ 6 * nfree g := by
  have h := meets g
  have cap := supply (x := y) (t := t) (by have := h.large; omega) h.left
  rw [volume,← occupied_card (x := y) h.ne h.left h.right] at cap
  have mem : up (keep g) ∈ occupied u v g.val y t :=
    mem_image_of_mem up ((monitored_iff _ _ _ _).mpr
      ⟨(keep_spec g).1,(keep_spec g).2.1⟩)
  have hn : nfree g = (occupied u v g.val y t).card - 1 := card_erase_of_mem mem
  have := (sufficient g).1
  omega

noncomputable def order : Fin (nfree g) ≃ ↥(free g) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

noncomputable def anchor (i : Fin (nfree g)) := (order g i).val

theorem anchor_inj : Function.Injective (anchor g) :=
  fun _ _ h => (order g).injective (Subtype.ext h)

theorem anchor_mem (i : Fin (nfree g)) :
    anchor g i ≠ up (keep g) ∧ anchor g i ∈ occupied u v g.val y t :=
  mem_erase.mp (order g i).property

theorem original (i : Fin (nfree g)) :
    ∃ e ∈ g.val, up e = anchor g i ∧ Within u v y (t/4) (anchor g i) := by
  obtain ⟨e,he,h⟩ := mem_image.mp (anchor_mem g i).2
  obtain ⟨m,t⟩ := (monitored_iff _ _ _ _).mp he
  exact ⟨e,m,h,h ▸ t⟩

noncomputable def old (i : Fin (nfree g)) := Classical.choose (original g i)
theorem old_spec (i : Fin (nfree g)) :
    old g i ∈ g.val ∧ up (old g i) = anchor g i ∧ Within u v y (t/4) (anchor g i) :=
  Classical.choose_spec (original g i)

theorem only_old (i : Fin (nfree g)) {e : Site T} (he : e ∈ g.val) (eq : up e = anchor g i) :
    e = old g i := by
  obtain ⟨m,f,d⟩ := old_spec g i
  have h := meets g
  have s := d.mono (show t/4 ≤ t/2 by omega)
  exact two_pass_unique h.ne (h.left _ s) (h.right _ s) he m eq f

theorem old_type (i : Fin (nfree g)) : EdgeType p (old g i) a b := by
  obtain ⟨m,f,d⟩ := old_spec g i
  have h := meets g
  have s := d.mono (show t/4 ≤ t/2 by omega)
  exact pair_type h.ne (h.left _ s) (h.right _ s) m f

end Kagome.Quantum
