import Kagome.Quantum.Disjoint

/-! Identify a charge with a physical annihilation row. Prove injectivity
of the triangle and exterior labels within each center and ordered pair. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Triangle
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} {p : Paint u v} {y : T} {a b : Hue} {t r : ℕ}
  (g : Root p y t r a b)
variable (i : Fin (nfree g)) (c : Word (nfree g))

theorem physical_charge (ψ : State (Site T)) (zero : c i = 0) :
    charge (ψ ∘ embed g) i c =
      Kagome.Triangle.weight c * row ψ (anchor g i) (rest g c i) := by
  rw [charge,if_pos zero]
  simp only [Function.comp_apply,swap_word g c i zero,setSide]
  have h := (old_spec g i).2.1
  have eq := row_formula ψ (old g i) (rest g c i)
    (fun e he => rest_clear g c i zero e (he.trans h))
  rw [h,side_zero,restore g c i zero] at eq
  rw [eq]

/-- The row label contains the anchor and the entire exterior.
It has no entry for the flip on the triangle being measured. -/
abbrev Entry (p : Paint u v) (y : T) (t r : ℕ) (a b : Hue) :=
  Σ g : Root p y t r a b, Fin (nfree g) × Word (nfree g)

noncomputable def entries (p : Paint u v) (y : T) (t r : ℕ) (a b : Hue) :=
  (univ : Finset (Entry p y t r a b)).filter fun z => z.2.2 z.2.1 = 0

noncomputable def label (z : Entry p y t r a b) : T × Finset (Site T) :=
  (anchor z.1 z.2.1,rest z.1 z.2.2 z.2.1)

theorem entry_inj : Set.InjOn (label (p:=p) (y:=y) (t:=t) (r:=r) (a:=a) (b:=b)) ↑(entries p y t r a b) := by
  rintro ⟨g,i,c⟩ hc ⟨g',j,d⟩ hd eq
  have z : c i = 0 := (mem_filter.mp hc).2
  have z' : d j = 0 := (mem_filter.mp hd).2
  change (anchor g i,rest g c i) = (anchor g' j,rest g' d j) at eq
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  have marks := forced_side (meets g).ne (old_spec g i).2.1
    ((old_spec g' j).2.1.trans e.symm) (old_type g i) (old_type g' j)
  have same : embed g c = embed g' d := by
    rw [← restore g c i z,← restore g' d j z',marks,f]
  have k := identify g c same
  subst g'
  have h := anchor_inj g e
  have l := embed_inj g same
  subst j
  subst d
  rfl

theorem rest_local {e : Site T} (off : up e ≠ anchor g i)
    (agree : ∀ k, anchor g k = up e → c k = 0) :
    e ∈ g.val ↔ e ∈ rest g c i := by
  have no : e ≠ old g i := fun eq => off ((congrArg up eq).trans (old_spec g i).2.1)
  rw [rest,mem_erase,and_iff_right no,unchanged g c e agree]

theorem rest_outside : SameExterior u v y t g.val (rest g c i) := by
  intro e off
  exact rest_local g i c (fun h => off (h.symm ▸ (old_spec g i).2.2))
    (fun k eq => (off (eq ▸ (old_spec g k).2.2)).elim)

end Kagome.Quantum
