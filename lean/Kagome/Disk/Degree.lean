import Kagome.Disk.Witness

/-!
The path-degree input to disk algebra. A square-free form kills two slots
equal to the same single-edge vector, with every other slot arbitrary.
A direction supported on m edge symbols cannot occur in more than m slots.
This gives a polynomial identity at every base point, even with retraced
edges and arbitrary complex coefficients on the steps.
-/

set_option autoImplicit false

namespace Kagome.Disk

open Finset

variable {E I K : Type*} [DecidableEq E]

def SquareFree (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ) : Prop :=
  ∀ (x : I → E → ℂ) (i j : I) (e : E), i ≠ j → x i = atom e → x j = atom e → B x = 0

variable [Fintype I] [DecidableEq I]

theorem witnessSquareFree {V F : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {P : Patch V E F} {w : I → E} (reg : Regular P) (a : Assignment P w) :
    SquareFree (witness a) := by
  intro x i j e ne hi hj
  obtain ⟨f,hf⟩ := reg.covered e
  exact witnessExcludesPair a x ne hf hf hi hj

noncomputable def direction (s : Finset K) (edge : K → E) (c : K → ℂ) : E → ℂ :=
  ∑ k ∈ s, c k • atom (edge k)

theorem tooManySlots {B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ} (sq : SquareFree B)
    (s : Finset K) (edge : K → E) (c : K → ℂ) (z : I → E → ℂ)
    (t : Finset I) (over : s.card < t.card) :
    B (t.piecewise (fun _ => direction s edge c) z) = 0 := by
  classical
  let choices (i : I) := if i ∈ t then s.image some else {none}
  let base (i : I) (k : Option K) := k.elim (z i) (fun a => atom (edge a))
  let factor (k : Option K) : ℂ := k.elim 1 c
  let g (i : I) (k : Option K) := factor k • base i k
  have expand : t.piecewise (fun _ => direction s edge c) z =
      (fun i => ∑ k ∈ choices i, g i k) := by
    funext i
    by_cases hi : i ∈ t
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hi, choices, if_pos hi, direction]
      rw [Finset.sum_image (fun _ _ _ _ he => Option.some.inj he)]
      rfl
    · simp [choices, hi, Finset.piecewise, g, factor, base]
  rw [expand, B.map_sum_finset (α := fun _ => Option K) g choices]
  apply Finset.sum_eq_zero
  intro r hr
  have into : Set.MapsTo r ↑t ↑(s.image some) := by
    intro i hi
    have hri := Fintype.mem_piFinset.mp hr i
    change i ∈ t at hi
    simpa only [choices, if_pos hi] using hri
  obtain ⟨i,hi,j,_,hne,heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (lt_of_le_of_lt Finset.card_image_le over) into
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (into hi)
  have hit : B (fun l => base l (r l)) = 0 := by
    apply sq _ i j (edge a) hne
    · rw [← ha]; rfl
    · rw [← heq, ← ha]; rfl
  change B (fun l => factor (r l) • base l (r l)) = 0
  rw [B.map_smul_univ (fun l => factor (r l)) (fun l => base l (r l)), hit, smul_zero]

omit [DecidableEq E] in
/-- Explicit expansion of the diagonal in a scalar variable. -/
theorem diagonalPower (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ)
    (z v : E → ℂ) (u : ℂ) :
    B (fun _ => z + u • v) = ∑ t : Finset I, u^t.card *
      B (t.piecewise (fun _ => v) (fun _ => z)) := by
  rw [add_comm]
  have h := B.map_add_univ (fun _ => u • v) (fun _ => z)
  apply h.trans
  apply Finset.sum_congr rfl
  intro t _
  let scalar (i : I) : ℂ := if i ∈ t then u else 1
  have eq : t.piecewise (fun _ => u • v) (fun _ => z) =
      fun i => scalar i • (t.piecewise (fun _ => v) (fun _ => z) i) := by
    funext i
    by_cases hi : i ∈ t <;> simp [Finset.piecewise, scalar, hi]
  rw [eq, B.map_smul_univ scalar (t.piecewise (fun _ => v) (fun _ => z))]
  simp [scalar, smul_eq_mul]

/-- At a variable base point all powers above the number of path steps drop
out. The step index may repeat an edge or give it the opposite sign. -/
theorem degreeCap {B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ} (sq : SquareFree B)
    (s : Finset K) (edge : K → E) (c : K → ℂ) (z : E → ℂ) (u : ℂ) :
    B (fun _ => z + u • direction s edge c) =
      ∑ t : Finset I with t.card ≤ s.card, u^t.card *
        B (t.piecewise (fun _ => direction s edge c) (fun _ => z)) := by
  rw [diagonalPower]
  symm
  apply Finset.sum_filter_of_ne
  intro t _ hn
  by_contra bad
  exact hn (by rw [tooManySlots sq s edge c _ t (lt_of_not_ge bad), mul_zero])

/-- Linear equations on the edge-space form. Identifying these with the
operator kernel remains separate. See Kagome.Span.Grid for the expansion. -/
structure FaceEquations {V F : Type*} (P : Patch V E F)
    (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ) : Prop where
  symmetric : ∀ (x : I → E → ℂ) (σ : Equiv.Perm I), B (fun i => x (σ i)) = B x
  squareFree : SquareFree B
  boundary : ∀ (x : I → E → ℂ) (i : I) (f : F),
    x i = atom (P.a f) + atom (P.b f) + atom (P.c f) → B x = 0

/-- If a finite cut expansion witnesses support of w, a single product
witnesses its support too. The new form obeys the face equations. It need
not reproduce the original amplitudes on other words. -/
theorem singleProductSuffices {V F J : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype J] {P : Patch V E F} (reg : Regular P) (w : I → E)
    (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ)
    (hs : ∀ (x : I → E → ℂ) (σ : Equiv.Perm I), B (fun i => x (σ i)) = B x)
    (exp : Expansion P B J) (hn : B (fun i => atom (w i)) ≠ 0) :
    ∃ C : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ, FaceEquations P C ∧
      Nonempty (Expansion P C Unit) ∧ C (fun i => atom (w i)) ≠ 0 := by
  obtain ⟨a⟩ := assignFromExpansion (w := w) B hs exp hn
  exact ⟨witness a, ⟨witnessSymmetric a, witnessSquareFree reg a, witnessCancels a⟩,
    ⟨witnessExpansion a⟩, witnessNonzero a⟩

end Kagome.Disk
