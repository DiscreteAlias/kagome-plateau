import Kagome.Cover.Tracks
import Kagome.Projection.Bulk

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

open Kagome.Spin Kagome.Projection
variable {T : Type} [AddCommGroup T] [DecidableEq T] {u v : T}
  {w : Finset (Site T)}
variable {V E F : Type} {P : Patch V E F} (c : Chart P (torus u v))

theorem in_chart (f : F) (e : Site T) :
    (torus u v).onFace (c.face f) e ↔ ∃ i, c.site i = e ∧ P.onFace f i := by
  have h := congrArg (fun S : Finset (Site T) => e ∈ S) (c.fits f)
  simp only [mem_insert,mem_singleton] at h
  unfold Patch.onFace
  rw [← h]
  grind

theorem on_chart (f : F) (e : E) :
    (torus u v).onFace (c.face f) (c.site e) ↔ P.onFace f e := by
  simp [in_chart]

variable [Fintype E] (w : Finset (Site T))

abbrev Index := ↥(inside c.site w)
abbrev Chains := Index c w → Chain E

def Via (r : Chains c w) (e d : Site T) : Prop :=
  ∃ i, c.site (listed (inside c.site w) i) = e ∧ ∃ k, c.site k = d ∧ (r i).has k

theorem via_mark (r : Chains c w) (i : Index c w) {k : E} (h : (r i).has k) :
    Via c w r (c.site i.val) (c.site k) := ⟨i,rfl,k,rfl,h⟩

theorem via_at (r : Chains c w) (i : Index c w) (d : Site T) :
    Via c w r (c.site i.val) d ↔ ∃ j, c.site j = d ∧ (r i).has j := by
  constructor
  · rintro ⟨l,h,m⟩
    have eq : l = i := Subtype.ext (c.site.injective h)
    rwa [eq] at m
  · exact fun h => ⟨i,rfl,h⟩

variable (r : Chains c w) (good : Routing P (listed (inside c.site w)) r)

include good in
theorem start_image {e : Site T} {f : F} (he : e ∈ w)
    (h : (torus u v).onFace (c.face f) e) : Via c w r e e := by
  obtain ⟨i,rfl,_⟩ := (in_chart c f e).mp h
  let m : Index c w := ⟨i,mem_filter.mpr ⟨mem_univ i,he⟩⟩
  exact via_mark c w r m (good.route m).contains

include good in
theorem unique_image {e d a b : Site T} {f : F}
    (ha : (torus u v).onFace (c.face f) a) (hb : (torus u v).onFace (c.face f) b)
    (ea : Via c w r e a) (db : Via c w r d b) : e = d := by
  obtain ⟨i,rfl,j,rfl,k⟩ := ea
  obtain ⟨s,rfl,t,rfl,m⟩ := db
  have eq := good.disjoint i s f ⟨j,(on_chart c f _).mp ha,k⟩ ⟨t,(on_chart c f _).mp hb,m⟩
  rw [eq]

include good in
theorem pair_image {e a : Site T} {f : F} (ea : Via c w r e a)
    (ha : (torus u v).onFace (c.face f) a) :
    Two (fun j => (torus u v).onFace (c.face f) j ∧ Via c w r e j) := by
  obtain ⟨i,rfl,j,rfl,k⟩ := ea
  obtain ⟨b,d,ne,pair⟩ := (good.route i).paired f ⟨j,(on_chart c f _).mp ha,k⟩
  refine ⟨c.site b,c.site d,c.site.injective.ne ne,?_⟩
  intro t
  change (_ ∧ Via c w r (c.site i.val) t) ↔ _
  rw [via_at]
  constructor
  · rintro ⟨h,j,rfl,hj⟩
    rcases (pair j).mp ⟨(on_chart c f _).mp h,hj⟩ with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · have go (j) (h : j = b ∨ j = d) := (pair j).mpr h
    rintro (rfl|rfl)
    · exact ⟨(on_chart c f _).mpr (go b (.inl rfl)).1,b,rfl,(go b (.inl rfl)).2⟩
    · exact ⟨(on_chart c f _).mpr (go d (.inr rfl)).1,d,rfl,(go d (.inr rfl)).2⟩

include good in
theorem link_image {e : Site T} (Q : Site T → Prop) (base : Q e)
    (step : ∀ {a b f}, (torus u v).onFace (c.face f) a → (torus u v).onFace (c.face f) b →
      Via c w r e a → Via c w r e b → (Q a ↔ Q b)) (d) (s : Via c w r e d) : Q d := by
  obtain ⟨i,rfl,j,rfl,hj⟩ := s
  have same (n) (hn : n ≤ (r i).n) :
      Q (c.site ((r i).node 0)) ↔ Q (c.site ((r i).node n)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_,f,ha,hb⟩ := (good.route i).steps n hn
      exact (ih (by omega)).trans (step ((on_chart c f _).mpr ha) ((on_chart c f _).mpr hb)
        (via_mark c w r i ⟨n,by omega,rfl⟩) (via_mark c w r i ⟨n+1,hn,rfl⟩))
  obtain ⟨m,hm,eq⟩ := (good.route i).contains
  obtain ⟨n,hn,rfl⟩ := hj
  rw [← eq] at base
  exact (same n hn).mp ((same m hm).mpr base)

def tracks (good : Routing P (listed (inside c.site w)) r) : Tracks u v w where
  domain := Set.range c.face
  uses := Via c w r
  start := by
    rintro e _ h ⟨f,rfl⟩ hh
    exact start_image c w r good h hh
  unique := by
    rintro e d _ a b ⟨f,rfl⟩
    exact unique_image c w r good
  paired := by
    rintro e i _ h ⟨f,rfl⟩
    exact pair_image c w r good h
  linked := by
    intro e Q h step
    exact link_image c w r good Q h (fun {_ _ f} => step ⟨f,rfl⟩)

end Kagome.Cover
