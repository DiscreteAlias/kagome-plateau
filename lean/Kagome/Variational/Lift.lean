import Kagome.Variational.Local

/-! Transport an isolated factor to a finite spin set. The map need only be
injective on a neighbourhood of its support. Input amplitudes are allowed
on an infinite reference lattice, but only subsets of B are summed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Spin Finset
open scoped ComplexConjugate

variable {E F : Type} [DecidableEq F]
  {B : Finset E} {g : E → F} {p : State E}

noncomputable def lift (B : Finset E) (g : E → F) (p : State E) : State F :=
  fun w => if w ⊆ B.image g then p (B.filter fun i => g i ∈ w) else 0

theorem lift_on (B : Finset E) (g : E → F) (p : State E) :
    On (B.image g) (lift B g p) := by
  intro w h
  by_contra m
  exact h (if_neg m)

theorem lift_at (d : Set.InjOn g B) (p : State E) {s : Finset E} (a : s ⊆ B) :
    lift B g p (s.image g) = p s := by
  rw [lift,if_pos (show s.image g ⊆ B.image g from image_mono g a)]
  congr 1
  ext i
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨hi,j,hj,e⟩
    exact d (a hj) hi e ▸ hj
  · exact fun m => ⟨a m,i,m,rfl⟩

theorem lift_sector (d : Set.InjOn g B) {k : ℕ} (s : Sector k p) :
    Sector k (lift B g p) := by
  intro w h
  rw [lift]
  split
  · rename_i a
    apply s
    let t := B.filter fun i => g i ∈ w
    have eq : t.image g = w := by
      ext i
      constructor
      · intro m
        obtain ⟨j,hj,rfl⟩ := mem_image.mp m
        exact (mem_filter.mp hj).2
      · intro m
        obtain ⟨j,hj,rfl⟩ := mem_image.mp (a m)
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,m⟩,rfl⟩
    have dj : Set.InjOn g t := fun _ hx _ hy => d (mem_filter.mp hx).1 (mem_filter.mp hy).1
    change t.card ≠ k
    rw [← card_image_iff.mpr dj,eq]
    exact h
  · rfl

def Faithful (B : Finset E) (g : E → F) (i : E) : Prop :=
  ∀ j ∈ B, g j = g i → j = i

theorem faithful_mem {i : E} (l : Faithful B g i) {s : Finset E} (a : s ⊆ B) :
    g i ∈ s.image g ↔ i ∈ s := by
  constructor
  · intro m
    obtain ⟨j,hj,e⟩ := mem_image.mp m
    exact l j (a hj) e ▸ hj
  · exact fun m => mem_image_of_mem g m

variable [DecidableEq E]

theorem lift_raise (d : Set.InjOn g B) (a : On B p) {i : E} (l : Faithful B g i)
    {s : Finset E} (m : s ⊆ B) :
    raise (g i) (lift B g p) (s.image g) = raise i p s := by
  rw [raise_apply,raise_apply]
  simp only [faithful_mem l m]
  split
  · rfl
  by_cases b : i ∈ B
  · rw [← image_insert,lift_at d p (insert_subset b m)]
  have z := (lift_on B g p).frozen (show g i ∉ B.image g from
    mt (faithful_mem l (Subset.refl _)).mp b)
  rw [z _ (mem_insert_self _ _),(a.frozen b) _ (mem_insert_self _ _)]

theorem lift_number (d : Set.InjOn g B) (p : State E) {i : E} (l : Faithful B g i)
    {s : Finset E} (m : s ⊆ B) :
    number (g i) (lift B g p) (s.image g) = number i p s := by
  simp only [number_apply,faithful_mem l m,lift_at d p m]

noncomputable def localBra (B : Finset E) (p q : State E) : ℂ :=
  ∑ s ∈ B.powerset, conj (p s) * q s

noncomputable def weightD (B : Finset E) (p : State E) : ℝ := (localBra B p p).re

variable [Fintype F]

omit [DecidableEq E] in
theorem local_bra (d : Set.InjOn g B) {r : State F} (a : On (B.image g) r) (t : State F) :
    bra r t = localBra B (fun s => r (s.image g)) (fun s => t (s.image g)) := by
  rw [bra_on a]
  symm
  apply sum_bij (fun s _ => s.image g)
  · intro s m
    exact mem_powerset.mpr (image_mono g (mem_powerset.mp m))
  · intro s hs w hw e
    ext i
    have eq : g i ∈ s.image g ↔ g i ∈ w.image g := by rw [e]
    by_cases m : i ∈ B
    · have l : Faithful B g i := fun _ n => d n m
      rwa [faithful_mem l (mem_powerset.mp hs),faithful_mem l (mem_powerset.mp hw)] at eq
    · exact iff_of_false (mt (show i ∈ s → i ∈ B from fun h => mem_powerset.mp hs h) m)
        (mt (show i ∈ w → i ∈ B from fun h => mem_powerset.mp hw h) m)
  · intro w m
    refine ⟨B.filter (fun i => g i ∈ w),mem_powerset.mpr (filter_subset _ _),?_⟩
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_powerset.mp m h)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩,rfl⟩
  · intro _ _
    rfl

omit [DecidableEq E] in
theorem lift_mass (d : Set.InjOn g B) (p : State E) :
    mass (lift B g p) = weightD B p := by
  rw [weightD,← Complex.ofReal_re (mass _),← bra_self,local_bra d (lift_on _ _ _)]
  apply congrArg Complex.re
  apply sum_congr rfl
  intro s a
  dsimp only
  rw [lift_at d p (mem_powerset.mp a)]

noncomputable def localBond (B : Finset E) (p : State E) (Δ : ℝ) (i j : E) : ℝ :=
  ((1/2:ℂ) * (localBra B (raise j p) (raise i p) + localBra B (raise i p) (raise j p))
    + (Δ:ℂ) * localBra B (number i p) (number j p)).re

theorem lift_bond (d : Set.InjOn g B) (a : On B p) {i j : E}
    (x : Faithful B g i) (y : Faithful B g j) (ne : g i ≠ g j) (Δ : ℝ) :
    Plateau.form (interaction Δ (g i) (g j)) (lift B g p) = localBond B p Δ i j := by
  let r := lift B g p
  have hr := lift_on B g p
  have hop {l m : E} (hl : Faithful B g l) (hm : Faithful B g m) :
      bra (raise (g l) r) (raise (g m) r) = localBra B (raise l p) (raise m p) := by
    rw [local_bra d (hr.raise _)]
    apply sum_congr rfl
    intro s w
    dsimp only [r]
    rw [lift_raise d a hl (mem_powerset.mp w),lift_raise d a hm (mem_powerset.mp w)]
  have occ : bra (number (g i) r) (number (g j) r) = localBra B (number i p) (number j p) := by
    rw [local_bra d (hr.number _)]
    apply sum_congr rfl
    intro s w
    dsimp only [r]
    rw [lift_number d p x (mem_powerset.mp w),lift_number d p y (mem_powerset.mp w)]
  change (bra r (interaction Δ (g i) (g j) r)).re = _
  rw [interaction_element ne,hop y x,hop x y,occ]
  rfl

end Kagome.Variational
