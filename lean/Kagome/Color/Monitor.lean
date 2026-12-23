import Kagome.Color.Support

/-! Deterministic supply of occupied up triangles under a pair of passing
tests. The count uses only the existence of a distant failed test. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] [Fintype T] {u v x y : T} {r s : ℕ}

/-- A walk escaping the closed ball forces at least one vertex at
each distance up to its radius. This works even with short periods. -/
theorem ball_lower (walk : Within u v x s y) (off : ¬ Within u v x r y) :
    r+1 ≤ (ball u v x r).card := by
  induction r with
  | zero => exact card_pos.mpr ⟨x,(mem_ball _ _ _ _ _).mpr (.here _)⟩
  | succ r ih =>
    have smaller : ¬ Within u v x r y := fun h => off (h.mono (by omega))
    have strict : ball u v x r ⊂ ball u v x (r+1) := by
      constructor
      · intro z hz
        rw [mem_ball] at hz ⊢
        exact hz.mono (by omega)
      · intro sub
        have every (n : ℕ) (z : T) (h : Within u v x n z) : Within u v x r z := by
          induction h with
          | here => exact .here _
          | step _ e k =>
            exact (mem_ball _ _ _ _ _).mp (sub ((mem_ball _ _ _ _ _).mpr (.step k e)))
        exact smaller (every s y walk)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih smaller) (card_lt_card strict))

variable [DecidableEq T] (p : Paint u v) (w : Finset (Site T))

def upAnchors (u v z : T) : Finset T := {z,z-u,z-v}

omit [Fintype T] in
theorem up_corner (z : T) : x ∈ upAnchors u v z ↔ z ∈ corners u v (x,false) := by
  simp [upAnchors,corners,eq_sub_iff_add_eq]
  grind

noncomputable def monitored (u v : T) (w : Finset (Site T)) (x : T) (t : ℕ) :=
  w.filter (fun e => up e ∈ ball u v x (t/4))

noncomputable def occupied (u v : T) (w : Finset (Site T)) (x : T) (t : ℕ) :=
  (monitored u v w x t).image up

theorem monitored_iff (e : Site T) (x : T) (t : ℕ) :
    e ∈ monitored u v w x t ↔ e ∈ w ∧ Within u v x (t/4) (up e) := by
  simp [monitored,mem_ball]

variable {p w} {a b : Hue} {t : ℕ}

theorem occupied_card (ne : a ≠ b) (ha : PassBall p w a x (t/2))
    (hb : PassBall p w b x (t/2)) :
    (occupied u v w x t).card = (monitored u v w x t).card := by
  apply card_image_of_injOn
  intro e he d hd eq
  obtain ⟨ew,ex⟩ := (monitored_iff w e x t).mp he
  obtain ⟨dw,_⟩ := (monitored_iff w d x t).mp hd
  have near := ex.mono (show t/4 ≤ t/2 by omega)
  exact two_pass_unique ne (ha _ near) (hb _ near) ew dw rfl eq.symm

theorem supply (ht : 16 ≤ t) (ha : PassBall p w a x (t/2)) :
    (ball u v x (t/8)).card ≤ 3 * (monitored u v w x t).card := by
  let send (e : Site T) := upAnchors u v (assign p (fun _ => a) e)
  have sub : ball u v x (t/8) ⊆ (monitored u v w x t).biUnion send := by
    intro y hy
    obtain ⟨z,⟨hz,hue⟩,_⟩ := rainbow p (y,false) a
    have near := (mem_ball _ _ _ _ _).mp hy
    have pass := ha z ((near.append (corner_close hz)).mono (by omega))
    obtain ⟨e,⟨ew,te⟩,_⟩ := pass.1 hue
    have loc := (near.append (sender_close hz te)).mono (show t/8+2 ≤ t/4 by omega)
    refine mem_biUnion.mpr ⟨e,(monitored_iff _ _ _ _).mpr ⟨ew,loc⟩,?_⟩
    unfold send
    rw [assign_forced p (fun _ => a) te hue,up_corner]
    exact hz
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have cap (e : Site T) : (send e).card ≤ 3 := by
    unfold send upAnchors
    exact card_insert_le _ _ |>.trans (Nat.succ_le_succ (card_le_two))
  simpa only [smul_eq_mul,mul_comm] using
    (sum_le_card_nsmul (monitored u v w x t) (fun e => (send e).card) 3 fun e _ => cap e)

theorem many_triangles (ht : 48 ≤ t) (event : Ambiguous p w x t r) :
    t ≤ 48 * ((occupied u v w x t).card - 1) := by
  obtain ⟨bad,a,b,ne,ha,hb⟩ := event
  obtain ⟨z,d,miss⟩ := (failed_iff p w x r).mp bad a
  have far : ¬ Within u v x (t/8) z := fun e => miss (ha z (e.mono (by omega)))
  have size := (ball_lower d far).trans (supply (by omega : 16 ≤ t) ha)
  rw [occupied_card ne ha hb]
  omega

end Kagome.Color
