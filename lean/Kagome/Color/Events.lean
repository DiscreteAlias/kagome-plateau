import Kagome.Color.Choice

/-! Word-level failures, switches and two-color ambiguity. These events
are distinct from the physical kernel test in the projection argument. -/
set_option autoImplicit false
namespace Kagome.Color
open Finset Kagome.Projection.Periodic

variable {T : Type} [AddCommGroup T] {u v : T}
  (p : Paint u v) (w : Finset (Site T)) (τ : ℕ) (x : T)

def Switch : Prop :=
  ¬ Failed p w x τ ∧ ∃ y, Adj u v x y ∧ ¬ Failed p w y τ ∧ chosen p w x ≠ chosen p w y

def Defect : Prop := Failed p w x τ ∨ Switch p w τ x

def Ambiguous (t r : ℕ) : Prop :=
  Failed p w x r ∧ ∃ a b, a ≠ b ∧ PassBall p w a x (t/2) ∧ PassBall p w b x (t/2)

theorem clean_pass (h : ¬ Defect p w τ x) : Pass p w (chosen p w x) x :=
  ((chosen_pass p w x τ).mpr (fun e => h (.inl e))) x (.here _)

theorem clean_edge {y : T} (h : ¬ Defect p w τ x) (hy : ¬ Defect p w τ y)
    (adj : Adj u v x y) : chosen p w x = chosen p w y := by
  by_contra ne
  exact h (.inr ⟨fun z => h (.inl z),y,adj,fun z => hy (.inl z),ne⟩)

theorem clean_constant {r : ℕ} (clear : ∀ y, Within u v x r y → ¬ Defect p w τ y)
    (y : T) (hy : Within u v x r y) : chosen p w y = chosen p w x := by
  induction hy with
  | here => rfl
  | step h e ih =>
    have z := clear _ (.step h e)
    have smaller := fun y (a : Within u v x _ y) => clear y (a.mono (Nat.le_succ _))
    exact (clean_edge p w τ _ z (smaller _ h) e.symm).trans (ih smaller)

theorem clean_ball {r : ℕ} (clear : ∀ y, Within u v x r y → ¬ Defect p w τ y) :
    PassBall p w (chosen p w x) x r := by
  intro y hy
  rw [← clean_constant p w τ x clear y hy]
  exact clean_pass p w τ _ (clear y hy)

theorem failure_witness {r : ℕ} (h : Failed p w x r) :
    ∃ y, Within u v x r y ∧ Defect p w τ y := by
  by_contra! clean
  exact h ⟨_,clean_ball p w τ x clean⟩

theorem no_switch (g : Generated u v) {a : Hue} (h : Global p w a) :
    ¬ Switch p w τ x := by
  rintro ⟨_,y,_,_,ne⟩
  exact ne (constant_choice p w x g h y)

theorem eventual_failure (g : Generated u v) (h : Switch p w τ x) :
    ∃ r, Failed p w x r := by
  by_contra! good
  have all := (global_iff p w (chosen p w x) x g).mpr
    (fun r => (chosen_pass p w x r).mpr (good r))
  exact no_switch p w τ x g all h

theorem ambiguity_at {t : ℕ} (ht : 4 ≤ t) (h : Switch p w τ x)
    (near : ¬ Failed p w x t) (far : Failed p w x (2*t)) :
    Ambiguous p w x t (2*t) := by
  obtain ⟨_,y,adj,_,ne⟩ := h
  have hx := (chosen_pass p w x t).mpr near
  have hy : PassBall p w (chosen p w y) y (t/2+1) :=
    chosen_best _ _ _ _ ⟨_,(hx.shrink (show t/2+1+1 ≤ t by omega)).neighbor adj⟩
  exact ⟨far,_,_,ne,hx.shrink (by omega),hy.neighbor adj.symm⟩

/-- Every switch is a two-color event on some dyadic scale. -/
theorem dyadic_switch (g : Generated u v) (base : 4 ≤ τ) (h : Switch p w τ x) :
    ∃ j : ℕ, Ambiguous p w x (2^j*τ) (2^(j+1)*τ) := by
  classical
  obtain ⟨r,hr⟩ := eventual_failure p w τ x g h
  have ex : ∃ j : ℕ, Failed p w x (2^(j+1)*τ) := by
    refine ⟨r,hr.mono ?_⟩
    have z : r+1 < 2^(r+1) := Nat.lt_two_pow_self
    exact le_trans (by omega : r ≤ 2^(r+1)) (Nat.le_mul_of_pos_right _ (by omega))
  let j := Nat.find ex
  have near : ¬ Failed p w x (2^j*τ) := by
    cases e : j with
    | zero => simpa using h.1
    | succ i =>
      have lt : i < Nat.find ex := (show i < j by omega)
      exact Nat.find_min ex lt
  have far : Failed p w x (2^(j+1)*τ) := Nat.find_spec ex
  have ht : 4 ≤ 2^j*τ := base.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨j,?_⟩
  rw [pow_succ',mul_assoc] at far ⊢
  exact ambiguity_at p w τ x ht h near far

end Kagome.Color
