import Kagome.Disk.Chain
import Kagome.Disk.Matching

/-!
A node of the chain is a crossed spin edge. Its link to the next node runs
through the unique common triangular face. On a rim edge the dual terminus
is the midpoint of that edge. A retained component is recorded by its ordered
chain, without artificially joining boundary edges to an exterior vertex.
-/

set_option autoImplicit false

namespace Kagome.Disk

variable {V E F I J : Type*} {P : Patch V E F} {A : V → Bool}

def Patch.link (P : Patch V E F) (e d : E) : Prop :=
  e ≠ d ∧ ∃ f, P.onFace f e ∧ P.onFace f d

def Patch.join (P : Patch V E F) (A : V → Bool) (e d : E) : Prop :=
  P.cross A e ∧ P.cross A d ∧ P.link e d

theorem joinSymm {e d : E} (h : P.join A e d) : P.join A d e := by
  obtain ⟨he, hd, ne, f, eF, dF⟩ := h
  exact ⟨hd, he, ne.symm, f, dF, eF⟩

theorem faceNeighbor {e d d' : E} {f : F} (h : P.join A e d) (h' : P.join A e d')
    (he : P.onFace f e) (hd : P.onFace f d) (hd' : P.onFace f d') : d = d' :=
  (mate P h.1 he).unique ⟨h.2.2.1.symm, hd, h.2.1⟩ ⟨h'.2.2.1.symm, hd', h'.2.1⟩

theorem cutSparse (reg : Regular P) (A : V → Bool) : Sparse (P.join A) := by
  refine ⟨fun h => joinSymm h, fun _ h => h.2.2.1 rfl, ?_⟩
  intro e a b c ha hb hc
  obtain ⟨f, ef, af⟩ := ha.2.2.2
  obtain ⟨g, eg, bg⟩ := hb.2.2.2
  obtain ⟨k, ek, ck⟩ := hc.2.2.2
  rcases reg.atMostTwo e f g k ef eg ek with rfl | rfl | rfl
  · exact .inl (faceNeighbor ha hb ef af bg)
  · exact .inr (.inl (faceNeighbor ha hc ef af ck))
  · exact .inr (.inr (faceNeighbor hb hc eg bg ck))

theorem rimCriterion (reg : Regular P) {e : E} (he : P.cross A e) :
    P.rim e ↔ (∀ y z, P.join A e y → P.join A e z → y = z) := by
  constructor
  · intro one y z hy hz
    obtain ⟨f, ef, yf⟩ := hy.2.2.2
    obtain ⟨g, eg, zg⟩ := hz.2.2.2
    have fg := one.unique ef eg
    subst g
    exact faceNeighbor hy hz ef yf zg
  · intro one
    obtain ⟨f, ef⟩ := reg.covered e
    obtain ⟨y, ⟨ny, fy, cy⟩, _⟩ := mate P he ef
    refine ⟨f, ef, ?_⟩
    intro g eg
    obtain ⟨z, ⟨nz, gz, cz⟩, _⟩ := mate P he eg
    have yz := one y z ⟨he, cy, ny.symm, f, ef, fy⟩ ⟨he, cz, nz.symm, g, eg, gz⟩
    subst z
    exact reg.common e y g f ny.symm eg gz ef fy

/-- An ordered simple path or cycle in the dual, including its assigned edge.
The order field rules out chords. Each face meets either zero or exactly
two members. Together with Regular.common this prevents repeated faces. -/
structure Route (P : Patch V E F) (e : E) (p : Chain E) : Prop where
  contains : p.has e
  positive : 0 < p.n
  steps : p.walk P.link
  order : ∀ i j, i ≤ p.n → j ≤ p.n → P.link (p.node i) (p.node j) →
    i+1 = j ∨ j+1 = i ∨ (1 < p.n ∧ ((i = 0 ∧ j = p.n) ∨ (j = 0 ∧ i = p.n)))
  ends : ∀ i ≤ p.n, P.rim (p.node i) ↔ (i = 0 ∨ i = p.n) ∧ ¬p.closes P.link
  paired : ∀ f, P.visits p.has f → Two (fun d => P.onFace f d ∧ p.has d)

/-- Select the component through e. Every incident link stays in that
component, so a disconnected part of the same cut is harmless. -/
theorem routeCut [Fintype E] (reg : Regular P) {e : E} (he : P.cross A e) :
    ∃ p, Route P e p ∧ (∀ d, p.has d → P.cross A d) ∧
      (∀ u v, p.has u → P.join A u v → p.has v) := by
  obtain ⟨p, hp⟩ := longestThrough (P.join A) e
  have sp := cutSparse reg A
  have closed := fun {u v} (hu : p.has u) (hv : P.join A u v) => chainClosed sp hp hu hv
  have positive : 0 < p.n := by
    obtain ⟨f, ef⟩ := reg.covered e
    obtain ⟨d, ⟨nd, fd, cd⟩, _⟩ := mate P he ef
    obtain ⟨i, hi, ei⟩ := hp.1
    obtain ⟨j, hj, dj⟩ := closed hp.1 ⟨he, cd, nd.symm, f, ef, fd⟩
    by_contra bad
    have ij : i = j := by omega
    exact nd (dj.symm.trans ((congrArg p.node ij.symm).trans ei))
  have each (i : ℕ) (hi : i ≤ p.n) : P.cross A (p.node i) := by
    cases i with
    | zero => exact (hp.2.1 0 positive).1
    | succ i => exact (hp.2.1 i hi).2.1
  have cross (d : E) (hd : p.has d) : P.cross A d := by
    obtain ⟨i, hi, rfl⟩ := hd
    exact each i hi
  refine ⟨p, ⟨hp.1, positive, fun i hi => (hp.2.1 i hi).2.2, ?_, ?_, ?_⟩,
    cross, fun _ _ => closed⟩
  · intro i j hi hj link
    exact chainOrder sp hp.2.1 hi hj ⟨each i hi, each j hj, link⟩
  · intro i hi
    rw [rimCriterion reg (each i hi), endCriterion sp hp positive hi]
    have loop : p.closes (P.join A) ↔ p.closes P.link :=
      ⟨fun h => ⟨h.1, h.2.2.2⟩,
       fun h => ⟨h.1, each 0 (Nat.zero_le _), each p.n le_rfl, h.2⟩⟩
    rw [loop]
  · rintro f ⟨u, fu, hu⟩
    have cu := cross u hu
    obtain ⟨a, b, ne, ab⟩ := twoSides P A f ⟨u, fu, cu⟩
    refine ⟨a, b, ne, ?_⟩
    intro d
    rw [← ab d]
    constructor
    · exact fun h => ⟨h.1, cross d h.2⟩
    · rintro ⟨fd, cd⟩
      by_cases eq : u = d
      · exact ⟨fd, eq ▸ hu⟩
      · exact ⟨fd, closed hu ⟨cu, cd, eq, f, fu, fd⟩⟩

/-- The combinatorial conclusion for a measured word. There is no reference
to the original cut or to a polynomial in this predicate. -/
structure Routing (P : Patch V E F) (w : I → E) (routes : I → Chain E) : Prop where
  route : ∀ i, Route P (w i) (routes i)
  occupied : ∀ i j, (routes i).has (w j) ↔ i = j
  disjoint : ∀ i j f, P.visits (routes i).has f → P.visits (routes j).has f → i = j

theorem routeAssignment [Fintype E] (reg : Regular P) {w : I → E} (a : Assignment P w) :
    ∃ routes, Routing P w routes := by
  choose routes proof using fun i => routeCut reg (a.selected i)
  have visits (i : I) (f : F) (h : P.visits (routes i).has f) :
      P.visits (P.cross (a.cut i)) f := by
    obtain ⟨e, hf, he⟩ := h
    exact ⟨e, hf, (proof i).2.1 _ he⟩
  refine ⟨routes, fun i => (proof i).1, ?_, ?_⟩
  · intro i j
    constructor
    · exact fun h => onlyAssigned a ((proof i).2.1 _ h)
    · rintro rfl
      exact (proof i).1.contains
  · exact fun i j f hi hj => assignedFaces a (visits i f hi) (visits j f hj)

/-- Main disk milestone. The expansion is a genuine assumption. A nonzero
value on the specified occupied edges forces disjoint, ordered dual routes.
This theorem includes diagonal polarization and component extraction. -/
theorem routeFromExpansion [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] (reg : Regular P) (w : I → E)
    (B : MultilinearMap ℂ (fun _ : I => E → ℂ) ℂ)
    (hs : ∀ (x : I → E → ℂ) (σ : Equiv.Perm I), B (fun i => x (σ i)) = B x)
    (exp : Expansion P B J) (hn : B (fun i => atom (w i)) ≠ 0) :
    ∃ routes, Routing P w routes := by
  obtain ⟨a⟩ := assignFromExpansion (w := w) B hs exp hn
  exact routeAssignment reg a

/-- As a check, the route conclusion by itself precludes two different
occupied slots on the same triangular face. -/
theorem noPair {w : I → E} {r : I → Chain E} (hr : Routing P w r) {i j : I} {f : F}
    (hi : P.onFace f (w i)) (hj : P.onFace f (w j)) : i = j :=
  hr.disjoint i j f ⟨w i, hi, (hr.route i).contains⟩ ⟨w j, hj, (hr.route j).contains⟩

end Kagome.Disk
