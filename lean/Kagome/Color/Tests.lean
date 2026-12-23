import Kagome.Color.Locality

/-! Physical tests for one measured spin subset. The same definitions are
used at every radius, independently of the selected color. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] {u v : T} (p : Paint u v)
  (w : Finset (Site T)) (a : Hue) (x : T)

def Pass : Prop :=
  (p.hue x = a → ∃! e, e ∈ w ∧ Touch u v e x) ∧
  (∀ e ∈ w, up e = x → HasColor p e a)

def PassBall (r : ℕ) : Prop := ∀ y, Within u v x r y → Pass p w a y

def Global : Prop := ∀ y, Pass p w a y

theorem center_iff : PassBall p w a x 0 ↔ Pass p w a x := by
  exact ⟨fun h => h x (.here _),fun h _ hy => hy.zero ▸ h⟩

theorem global_iff (g : Generated u v) : Global p w a ↔ ∀ r, PassBall p w a x r := by
  refine ⟨fun h _ y _ => h y,?_⟩
  intro h y
  obtain ⟨r,hr⟩ := reachable g x y
  exact h r y hr

theorem pass_local {w' : Finset (Site T)}
    (eq : ∀ e, Within u v x 1 (up e) → (e ∈ w ↔ e ∈ w')) :
    Pass p w a x ↔ Pass p w' a x := by
  have atStar (e) : (e ∈ w ∧ Touch u v e x) ↔ (e ∈ w' ∧ Touch u v e x) := by
    by_cases h : Touch u v e x
    · rw [eq e h.close]
    · simp [h]
  have atFace (e) : (e ∈ w → up e = x → HasColor p e a) ↔
      (e ∈ w' → up e = x → HasColor p e a) := by
    by_cases h : up e = x
    · rw [eq e (h.symm ▸ Within.here 1)]
    · simp [h]
  unfold Pass ExistsUnique
  simp_rw [atStar,atFace]

def EdgeType (e : Site T) (a b : Hue) : Prop :=
  (p.hue ((torus u v).src e) = a ∧ p.hue ((torus u v).dst e) = b) ∨
  (p.hue ((torus u v).src e) = b ∧ p.hue ((torus u v).dst e) = a)

variable {p w a x} {b : Hue} {r s : ℕ}

theorem PassBall.shrink (h : PassBall p w a x r) (le : s ≤ r) : PassBall p w a x s :=
  fun y hy => h y (hy.mono le)

theorem PassBall.neighbor {y : T} (h : PassBall p w a x (r+1)) (e : Adj u v x y) :
    PassBall p w a y r :=
  fun z hz => h z (by rw [add_comm r]; exact e.one.append hz)

theorem pair_type (ne : a ≠ b) (ha : Pass p w a x) (hb : Pass p w b x)
    {e : Site T} (he : e ∈ w) (hx : up e = x) : EdgeType p e a b := by
  have h₁ := ha.2 e he hx
  have h₂ := hb.2 e he hx
  unfold HasColor at h₁ h₂
  unfold EdgeType
  grind

theorem forced_side (ne : a ≠ b) {e d : Site T} (he : up e = x) (hd : up d = x)
    (te : EdgeType p e a b) (td : EdgeType p d a b) : e = d := by
  obtain ⟨h₁,h₂,h₃⟩ := triple (p.hue x)
  obtain ⟨hu,hv,_⟩ := hue_triangle p x
  rw [anchored] at he hd
  rcases he with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> try rfl
  all_goals
    simp only [EdgeType,(endpoints_h u v x).1,(endpoints_h u v x).2,(endpoints_v u v x).1,
      (endpoints_v u v x).2,(endpoints_d u v x).1,(endpoints_d u v x).2,hu,hv] at te td
    grind

theorem two_pass_unique (ne : a ≠ b) (ha : Pass p w a x) (hb : Pass p w b x)
    {e d : Site T} (he : e ∈ w) (hd : d ∈ w) (ex : up e = x) (dx : up d = x) :
    e = d := forced_side ne ex dx (pair_type ne ha hb he ex) (pair_type ne ha hb hd dx)

theorem global_iff_stars :
    Global p w a ↔ (∀ y, p.hue y = a → ∃! e, e ∈ w ∧ Touch u v e y) ∧
      ∀ e ∈ w, HasColor p e a := by
  exact ⟨fun h => ⟨fun y => (h y).1,fun e he => (h (up e)).2 e he rfl⟩,
    fun ⟨h,k⟩ y => ⟨h y,fun e he _ => k e he⟩⟩

theorem two_global_iff (ne : a ≠ b) :
    Global p w a ∧ Global p w b ↔
      (∀ y, p.hue y = a ∨ p.hue y = b → ∃! e, e ∈ w ∧ Touch u v e y) ∧
        ∀ e ∈ w, EdgeType p e a b := by
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨fun y h => h.elim (ha y).1 (hb y).1,
      fun e he => pair_type ne (ha _) (hb _) he rfl⟩
  · rintro ⟨h,k⟩
    constructor <;> intro y
    · refine ⟨fun hy => h y (.inl hy),fun e he _ => ?_⟩
      exact (k e he).elim (fun z => .inl z.1) (fun z => .inr z.2)
    · refine ⟨fun hy => h y (.inr hy),fun e he _ => ?_⟩
      exact (k e he).elim (fun z => .inr z.2) (fun z => .inl z.1)

end Kagome.Color
