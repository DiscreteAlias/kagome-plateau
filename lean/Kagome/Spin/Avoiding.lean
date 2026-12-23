import Kagome.Spin.Forbidden

/-! A version of the support theorem with an arbitrary set of sites forced
up in every contributing configuration. Apply it to the whole rim for
the finite sample in a uniform field. -/
set_option autoImplicit false
namespace Kagome.Spin
open Kagome.Disk Kagome.Span Kagome.Span.Grid Finset

variable {V E F I : Type} {P : Patch V E F} {D : Finset E} {w : I → E}

def Misses (D : Finset E) (r : I → Chain E) : Prop :=
  ∀ i e, e ∈ D → ¬ (r i).has e

theorem extract_avoiding [Fintype E] (reg : Regular P) (a : Assignment P w)
    (free : ∀ i e, e ∈ D → ¬P.cross (a.cut i) e) :
    ∃ r, Routing P w r ∧ Misses D r := by
  choose r proof using fun i => routeCut reg (a.selected i)
  have visits (i : I) (f : F) (h : P.visits (r i).has f) :
      P.visits (P.cross (a.cut i)) f := by
    obtain ⟨e,hf,he⟩ := h
    exact ⟨e,hf,(proof i).2.1 _ he⟩
  refine ⟨r,⟨fun i => (proof i).1,?_,?_⟩,fun i e he a' => free i e he ((proof i).2.1 e a')⟩
  · intro i j
    constructor
    · exact fun h => onlyAssigned a ((proof i).2.1 _ h)
    · rintro rfl
      exact (proof i).1.contains
  · exact fun i j f hi hj => assignedFaces a (visits i f hi) (visits j f hj)

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem restore_avoids [DecidableEq E] (a : (I → E) → ℂ)
    (kills : ∀ w i, w i ∈ D → a w = 0) : Avoids D (restore a) := by
  intro s e he hs
  rw [restore]
  split
  · rename_i card
    have hit : e ∈ occ (Classical.choose (list_set s card)) := by
      rw [Classical.choose_spec (list_set s card)]
      exact hs
    obtain ⟨i,_,eq⟩ := mem_image.mp hit
    exact kills _ i (eq.symm ▸ he)
  · rfl

theorem witness_avoids [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (a : Assignment P w) (free : ∀ i e, e ∈ D → ¬P.cross (a.cut i) e) :
    Avoids D (restore (fun v : I → E => witness a (atom ∘ v))) := by
  apply restore_avoids
  intro v j hj
  rw [witnessValue]
  apply sum_eq_zero
  intro σ _
  apply prod_eq_zero (mem_univ (σ.symm j))
  rw [Equiv.apply_symm_apply]
  by_contra nz
  exact free _ _ hj ((entry_ne_zero P (a.cut (σ.symm j)) (v j)).mp nz)

variable {m n : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem grid_avoiding_assignment (hm : 0 < m) (hn : 0 < n)
    {D : Finset (Edge m n)} {w : I → Edge m n} {r : I → Chain (Edge m n)}
    (route : Routing (grid m n) w r) (miss : Misses D r) :
    ∃ a : Assignment (grid m n) w, ∀ i e, e ∈ D → ¬(grid m n).cross (a.cut i) e := by
  choose A hA using fun i => gridCut (route.route i)
  refine ⟨⟨A,fun i => (hA i _).mpr (route.route i).contains,?_⟩,?_⟩
  · intro i j e hi hj
    obtain ⟨f,hf⟩ := gridCovered hm hn e
    exact route.disjoint i j f ⟨e,hf,(hA i e).mp hi⟩ ⟨e,hf,(hA j e).mp hj⟩
  · exact fun i e he cross => miss i e he ((hA i e).mp cross)

/-- Kernel support with any subset D forbidden, including each site of
every route, not only its distinguished occupied edge. -/
theorem blocked_word (hm : 0 < m) (hn : 0 < n) (D : Finset (Edge m n)) (w : I → Edge m n) :
    (∃ ψ : State (Edge m n), K (grid m n) ψ = 0 ∧ Avoids D ψ ∧ words ψ w ≠ 0) ↔
      ∃ r, Routing (grid m n) w r ∧ Misses D r := by
  constructor
  · rintro ⟨ψ,h,avoid,nz⟩
    obtain ⟨a,free⟩ := blocked_assignment (gridExact m n) ((kernel_iff _ _).mp h) avoid w nz
    exact extract_avoiding (gridRegular hm hn) a free
  · rintro ⟨r,h,miss⟩
    obtain ⟨a,free⟩ := grid_avoiding_assignment hm hn h miss
    have eqs : FaceEquations (grid m n) (witness a) :=
      ⟨witnessSymmetric a,witnessSquareFree (gridRegular hm hn) a,witnessCancels a⟩
    have coeff := readWords eqs
    refine ⟨_,cancels_kernel (restore_cancels coeff),witness_avoids a free,?_⟩
    rw [words_restore coeff.symmetric coeff.repeated]
    exact witnessNonzero a

omit [Fintype I] [DecidableEq I] in
theorem closed_iff [Fintype E] {r : I → Chain E} (h : Routing P w r) :
    Misses (rim P) r ↔ ∀ i, (r i).closes P.link := by
  constructor
  · intro miss i
    by_contra openPath
    have z : P.rim ((r i).node 0) :=
      ((h.route i).ends 0 (Nat.zero_le _)).mpr ⟨.inl rfl,openPath⟩
    exact miss i _ ((on_rim _ _).mpr z) ⟨0, Nat.zero_le _, rfl⟩
  · rintro close i e he ⟨j,hj,rfl⟩
    exact (((h.route i).ends j hj).mp ((on_rim _ _).mp he)).2 (close i)

theorem gridBlocked (hm : 0 < m) (hn : 0 < n) (D s : Finset (Edge m n)) :
    (∃ ψ : State (Edge m n), K (grid m n) ψ = 0 ∧ Avoids D ψ ∧ ψ s ≠ 0) ↔
      ∃ r, Routing (grid m n) (listed s) r ∧ Misses D r := by
  simpa only [listed_value] using blocked_word hm hn D (listed s)

theorem gridUniformKernel (hm : 0 < m) (hn : 0 < n) (s : Finset (Edge m n)) :
    (∃ ψ : State (Edge m n), uniformK (grid m n) ψ = 0 ∧ ψ s ≠ 0) ↔
      ∃ r, Routing (grid m n) (listed s) r ∧ ∀ i, (r i).closes (grid m n).link := by
  simp only [uniform_kernel,and_assoc]
  rw [gridBlocked hm hn]
  exact exists_congr fun _ => and_congr_right fun h => closed_iff h

theorem gridUniformGround (hm : 0 < m) (hn : 0 < n) {J : ℝ} (hJ : 0 < J)
    (s : Finset (Edge m n)) :
    (∃ ψ : State (Edge m n), Ground (uniformH (grid m n) J) ψ ∧ 0 < Complex.normSq (ψ s)) ↔
      ∃ r, Routing (grid m n) (listed s) r ∧ ∀ i, (r i).closes (grid m n).link := by
  rw [← gridUniformKernel hm hn s]
  constructor
  · rintro ⟨ψ,g,p⟩
    exact ⟨ψ,(uniform_kernel _ _).mpr
      (((uniform_ground _ (gridRegular hm hn) hJ _).mp g).2),(prob_iff _).mp p⟩
  · rintro ⟨ψ,h,nz⟩
    obtain ⟨k,d⟩ := (uniform_kernel _ _).mp h
    obtain ⟨c,u,p⟩ := rescale nz
    refine ⟨_,(uniform_ground _ (gridRegular hm hn) hJ _).mpr ⟨u,?_,?_⟩,p⟩
    · rw [map_smul,k,smul_zero]
    · intro t e he ht
      rw [Pi.smul_apply,d t e he ht,smul_zero]

end Kagome.Spin
