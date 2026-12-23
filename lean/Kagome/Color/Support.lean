import Kagome.Color.Assignment

/-! Deterministic covering and localization of all signed errors.
The proof works on wrapping balls and for every threshold. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] [Fintype T] {u v : T} (p : Paint u v)
  (w : Finset (Site T)) (τ : ℕ)

noncomputable def marked (P : T → Prop) : Finset T := by
  classical
  exact univ.filter P

omit [AddCommGroup T] in
theorem mem_marked (P : T → Prop) (x : T) : x ∈ marked P ↔ P x := by
  classical
  simp [marked]

noncomputable def failures (r : ℕ) := marked (fun x => Failed p w x r)
noncomputable def switches := marked (Switch p w τ)
noncomputable def defects := marked (Defect p w τ)
noncomputable def ambiguities (R : ℕ) := marked (fun x => Ambiguous p w x τ (3*R))

theorem disjoint_events : Disjoint (failures p w τ) (switches p w τ) := by
  refine disjoint_left.mpr fun x h k => ?_
  exact ((mem_marked _ _).mp k).1 ((mem_marked (fun z => Failed p w z τ) x).mp h)

theorem defect_count :
    (defects p w τ).card = (failures p w τ).card + (switches p w τ).card := by
  classical
  have eq : defects p w τ = failures p w τ ∪ switches p w τ := by
    ext x
    simp only [defects,mem_marked,Defect,failures,switches,mem_union]
  rw [eq,card_union_of_disjoint (disjoint_events _ _ _)]

theorem deterministic_cover (r : ℕ) :
    (failures p w r).card ≤ (ball u v 0 r).card * (defects p w τ).card := by
  apply ball_cover
  intro y hy
  obtain ⟨z,d,hz⟩ := failure_witness p w τ y (r := r) ((mem_marked (fun z => Failed p w z r) y).mp hy)
  exact ⟨z,(mem_marked _ _).mpr hz,d⟩

theorem empty_iff_global (g : Generated u v) :
    defects p w τ = ∅ ↔ ∃ a, Global p w a := by
  constructor
  · intro h
    have clear (y : T) : ¬ Defect p w τ y := by
      intro e
      have : y ∈ defects p w τ := (mem_marked _ _).mpr e
      simp [h] at this
    refine ⟨chosen p w 0,?_⟩
    intro y
    obtain ⟨r,d⟩ := reachable g 0 y
    exact clean_ball p w τ 0 (r := r) (fun z _ => clear z) y d
  · rintro ⟨a,h⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases (mem_marked _ _).mp hx with f|s
    · exact f ⟨a,fun y _ => h y⟩
    · exact no_switch p w τ x g h s

variable [DecidableEq T]

/-- Any set where the deficit is supported within two steps of D admits
this estimate, including a local disk where D consists only of switches. -/
theorem absolute_near (S D : Finset T)
    (loc : ∀ x ∈ S, signed p w x ≠ 0 → ∃ y ∈ D, Within u v x 2 y) :
    (∑ x ∈ S, |signed p w x|) ≤ 34 * ((ball u v 0 2).card : ℤ) * D.card := by
  let A := S.filter (fun x => signed p w x ≠ 0)
  have cover : A.card ≤ (ball u v 0 2).card * D.card :=
    ball_cover u v 2 D A fun x hx => loc x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have sub : A ⊆ S := filter_subset _ _
  rw [← sum_subset sub]
  · apply (sum_le_card_nsmul A _ 34 (fun x _ => signed_bound p w x)).trans
    rw [nsmul_eq_mul,mul_comm _ (34 : ℤ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cover) (by norm_num)
  · intro x hx off
    have eq : signed p w x = 0 := by
      by_contra h
      exact off (mem_filter.mpr ⟨hx,h⟩)
    rw [eq,abs_zero]

theorem absolute_total :
    (∑ x, |signed p w x|) ≤ 850 * ((defects p w τ).card : ℤ) := by
  apply le_trans (absolute_near p w univ (defects p w τ) ?_)
  · have b : ((ball u v 0 2).card : ℤ) ≤ 25 := by exact_mod_cast ball_upper u v 0 2
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  · intro x _ nz
    obtain ⟨y,d,h⟩ := signed_witness p w τ x nz
    exact ⟨y,(mem_marked _ _).mpr h,d⟩

theorem global_imbalance :
    6 * |(packing T : ℤ) - w.card| ≤ 850 * ((defects p w τ).card : ℤ) := by
  have h := (abs_sum_le_sum_abs (signed p w) univ).trans (absolute_total p w τ)
  rw [signed_balance,abs_mul,abs_of_pos (by decide : (0:ℤ) < 6)] at h
  exact h

theorem defect_required (ne : w.card ≠ packing T) : (defects p w τ).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro bad
  have h := global_imbalance p w τ
  rw [bad,card_empty,Nat.cast_zero,mul_zero] at h
  have z : |(packing T : ℤ) - w.card| = 0 := by
    have := abs_nonneg ((packing T : ℤ) - w.card)
    omega
  rw [abs_eq_zero] at z
  omega

/-- The local term used when no failed test lies near the patch. -/
theorem only_switches (x : T) (r : ℕ)
    (clear : ∀ y, Within u v x (r+2) y → ¬ Failed p w y τ) :
    (∑ y ∈ ball u v x r, |signed p w y|) ≤
      850 * (((switches p w τ ∩ ball u v x (r+2)).card : ℤ)) := by
  apply le_trans (absolute_near p w _ (switches p w τ ∩ ball u v x (r+2)) ?_)
  · have b : ((ball u v 0 2).card : ℤ) ≤ 25 := by exact_mod_cast ball_upper u v 0 2
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  · intro y hy nz
    obtain ⟨z,d,h⟩ := signed_witness p w τ y nz
    have near := ((mem_ball _ _ _ _ _).mp hy).append d
    exact ⟨z,mem_inter.mpr ⟨(mem_marked _ _).mpr (h.resolve_left (clear z near)),
      (mem_ball _ _ _ _ _).mpr near⟩,d⟩

end Kagome.Color
