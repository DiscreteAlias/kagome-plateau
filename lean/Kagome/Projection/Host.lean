import Kagome.Projection.Rectangle
import Kagome.Patch

/-! Face matching is an equality of unordered triples. No orientation or
face order is required from a user of the embedding theorem. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Projection
open Kagome.Spin Kagome.Disk Kagome.Span.Grid Finset

variable {U V E W F A : Type} [DecidableEq W]

theorem rotate_term (a b c : W) : localK a b c = localK b c a := by
  have q : Q a b c = Q b c a := by unfold Q; ac_rfl
  have d : Qdag a b c = Qdag b c a := by unfold Qdag; ac_rfl
  rw [localK,localK,q,d]
  ac_rfl

theorem reflect_term (a b c : W) : localK a b c = localK a c b := by
  have q : Q a b c = Q a c b := by unfold Q; ac_rfl
  have d : Qdag a b c = Qdag a c b := by unfold Qdag; ac_rfl
  rw [localK,localK,q,d,numbers_commute a b,numbers_commute b c,numbers_commute c a]
  ac_rfl

theorem unordered_term {a b c d e f : W} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (h : ({a,b,c} : Finset W) = {d,e,f}) : localK a b c = localK d e f := by
  have ha : a ∈ ({d,e,f} : Finset W) := by rw [← h]; simp
  have hb : b ∈ ({d,e,f} : Finset W) := by rw [← h]; simp
  have hc : c ∈ ({d,e,f} : Finset W) := by rw [← h]; simp
  simp only [mem_insert,mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> try contradiction
  all_goals first
    | rfl
    | exact rotate_term _ _ _
    | exact (rotate_term _ _ _).symm
    | exact reflect_term _ _ _
    | exact (rotate_term _ _ _).trans (reflect_term _ _ _)
    | exact (rotate_term _ _ _).symm.trans (reflect_term _ _ _)

/-- Place the spins and faces. The only compatibility test is incidence. -/
structure Chart (P : Patch V E F) (H : Patch U W A) where
  site : E ↪ W
  face : F ↪ A
  fits : ∀ f, ({site (P.a f),site (P.b f),site (P.c f)} : Finset W) =
    {H.a (face f),H.b (face f),H.c (face f)}

variable {P : Patch V E F} {H : Patch U W A} (c : Chart P H)

theorem chart_term (f : F) :
    localK (c.site (P.a f)) (c.site (P.b f)) (c.site (P.c f)) =
      localK (H.a (c.face f)) (H.b (c.face f)) (H.c (c.face f)) :=
  unordered_term (c.site.injective.ne (P.dab f)) (c.site.injective.ne (P.dbc f))
    (c.site.injective.ne (P.dca f)) (c.fits f)

variable [Fintype W]

noncomputable def hostFace (H : Patch U W A) (ψ : State W) (a : A) : ℝ :=
  faceWeight (H.a a) (H.b a) (H.c a) ψ

theorem chart_weight (ψ : State W) (f : F) :
    faceWeight (c.site (P.a f)) (c.site (P.b f)) (c.site (P.c f)) ψ =
      hostFace H ψ (c.face f) := by
  apply Complex.ofReal_injective
  rw [hostFace,← local_square,← local_square,chart_term]

variable [Fintype F] [Fintype A] [DecidableEq A]

noncomputable def occurs (a : A) : ℝ := ∑ f, if c.face f = a then (1 : ℝ) else 0

omit [Fintype A] [Fintype W] in
theorem occurs_nonneg (a : A) : 0 ≤ occurs c a :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem chart_cost (ψ : State W) :
    cost c.site ψ P = ∑ a, occurs c a * hostFace H ψ a := by
  unfold cost occurs
  simp_rw [chart_weight c,Finset.sum_mul]
  rw [sum_comm (f := fun a f => (if c.face f = a then (1 : ℝ) else 0) * hostFace H ψ a)]
  simp [ite_mul]

omit [DecidableEq A] in
theorem cost_le_host (ψ : State W) : cost c.site ψ P ≤ weight H ψ := by
  unfold cost
  simp_rw [chart_weight c]
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => face_nonneg _ _ _ _)

end Kagome.Projection
