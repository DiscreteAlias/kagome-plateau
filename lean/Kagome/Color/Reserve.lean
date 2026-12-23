import Kagome.Color.Monitor

/-! Exterior agreement and reservation for the physical ambiguity event.
The proofs concern words and use no assumptions about their amplitudes. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] {u v x : T} {p : Paint u v}
  {w w' : Finset (Site T)} {a b : Hue} {t r : ℕ}

def SameExterior (u v x : T) (t : ℕ) (w w' : Finset (Site T)) : Prop :=
  ∀ e, ¬ Within u v x (t/4) (up e) → (e ∈ w ↔ e ∈ w')

theorem failed_survives (ht : 8 ≤ t) (outside : SameExterior u v x t w w')
    (bad : Failed p w x r) (ha : PassBall p w a x (t/2)) :
    ∃ y, Within u v x r y ∧ ¬ Pass p w' a y := by
  obtain ⟨y,dy,fail⟩ := (failed_iff p w x r).mp bad a
  have d : ¬ Within u v x (t/2) y := fun h => fail (ha y h)
  have same (e : Site T) (near : Within u v y 1 (up e)) : e ∈ w ↔ e ∈ w' :=
    outside e fun h => d ((h.append near.symm).mono (by omega))
  exact ⟨y,dy,fun h => fail ((pass_local p w a y same).mpr h)⟩

theorem reserved_failure (ht : 8 ≤ t) (hr : t/4 ≤ r)
    (outside : SameExterior u v x t w w') (bad : Failed p w x r)
    (ne : a ≠ b) (ha : PassBall p w a x (t/2)) (hb : PassBall p w b x (t/2))
    {e : Site T} (near : Within u v x (t/4) (up e)) (old : e ∈ w) (keep : e ∈ w') :
    Failed p w' x r := by
  apply (failed_iff p w' x r).mpr
  intro c
  by_cases ca : c = a
  · subst c
    exact failed_survives ht outside bad ha
  by_cases cb : c = b
  · subst c
    exact failed_survives ht outside bad hb
  refine ⟨up e,near.mono hr,?_⟩
  intro pass
  have other := pass.2 e keep rfl
  have d := near.mono (show t/4 ≤ t/2 by omega)
  have typ := pair_type ne (ha _ d) (hb _ d) old rfl
  unfold HasColor at other
  unfold EdgeType at typ
  grind

variable [Fintype T] [DecidableEq T]

theorem reserve_exists (ht : 48 ≤ t) (event : Ambiguous p w x t r) :
    ∃ e ∈ w, Within u v x (t/4) (up e) ∧
      t ≤ 48 * ((occupied u v w x t).erase (up e)).card := by
  have size := many_triangles ht event
  have pos : 0 < (occupied u v w x t).card := by omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  obtain ⟨old,near⟩ := (monitored_iff _ _ _ _).mp he
  exact ⟨e,old,near,by rwa [card_erase_of_mem hy]⟩

theorem group_unique (outside : SameExterior u v x t w w')
    (same : occupied u v w x t = occupied u v w' x t)
    (ne : a ≠ b) (ha : PassBall p w a x (t/2)) (hb : PassBall p w b x (t/2))
    (ha' : PassBall p w' a x (t/2)) (hb' : PassBall p w' b x (t/2)) : w = w' := by
  ext e
  by_cases near : Within u v x (t/4) (up e)
  · have d := near.mono (show t/4 ≤ t/2 by omega)
    constructor
    · intro he
      have m : up e ∈ occupied u v w' x t := same ▸
        mem_image_of_mem up ((monitored_iff w _ _ _).mpr ⟨he,near⟩)
      obtain ⟨f,hf,eq⟩ := mem_image.mp m
      have k := ((monitored_iff _ _ _ _).mp hf).1
      have id := forced_side ne rfl eq (pair_type ne (ha _ d) (hb _ d) he rfl)
        (pair_type ne (ha' _ d) (hb' _ d) k eq)
      exact id.symm ▸ k
    · intro he
      have m : up e ∈ occupied u v w x t := same.symm ▸
        mem_image_of_mem up ((monitored_iff w' _ _ _).mpr ⟨he,near⟩)
      obtain ⟨f,hf,eq⟩ := mem_image.mp m
      have k := ((monitored_iff _ _ _ _).mp hf).1
      have id := forced_side ne rfl eq (pair_type ne (ha' _ d) (hb' _ d) he rfl)
        (pair_type ne (ha _ d) (hb _ d) k eq)
      exact id.symm ▸ k
  · exact outside e near

end Kagome.Color
