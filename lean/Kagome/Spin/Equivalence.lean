import Kagome.Spin.States

/-! A complex-linear equivalence for the complete fixed-number kernel on
any finite patch. These vector spaces retain amplitudes and their phases. -/
set_option autoImplicit false
namespace Kagome.Spin
open Kagome.Span Kagome.Disk Finset

variable {V E F I : Type} [DecidableEq E] [Fintype E] [Fintype F]

def physicalSpace (P : Patch V E F) (k : ℕ) : Submodule ℂ (State E) where
  carrier := {ψ | Sector k ψ ∧ K P ψ = 0}
  zero_mem' := ⟨fun _ _ => rfl,map_zero _⟩
  add_mem' := by
    rintro ψ φ ⟨a,b⟩ ⟨c,d⟩
    exact ⟨fun s h => by rw [Pi.add_apply,a _ h,c _ h,add_zero],by rw [map_add,b,d,add_zero]⟩
  smul_mem' := by
    rintro t ψ ⟨a,b⟩
    exact ⟨fun s h => by rw [Pi.smul_apply,a _ h,smul_zero],by rw [map_smul,b,smul_zero]⟩

def solutionSpace (P : Patch V E F) (I : Type) [DecidableEq I] :
    Submodule ℂ ((I → E) → ℂ) where
  carrier := {a | CoeffEq P a}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ _ _ _ => rfl,by intros; simp⟩
  add_mem' := by
    intro a b ha hb
    change CoeffEq P a at ha
    change CoeffEq P b at hb
    refine ⟨fun w σ => congrArg₂ (· + ·) (ha.symmetric w σ) (hb.symmetric w σ),?_,?_⟩
    · intro w i j h e
      rw [Pi.add_apply,ha.repeated w i j h e,hb.repeated w i j h e,add_zero]
    · intro w i f
      simp only [Pi.add_apply]
      linear_combination ha.cancel w i f + hb.cancel w i f
  smul_mem' := by
    intro c a h
    change CoeffEq P a at h
    refine ⟨fun w σ => congrArg (c • ·) (h.symmetric w σ),?_,?_⟩
    · intro w i j ne e
      rw [Pi.smul_apply,h.repeated w i j ne e,smul_zero]
    · intro w i f
      simp only [Pi.smul_apply,← smul_add,h.cancel w i f,smul_zero]

noncomputable def kernelEquiv (P : Patch V E F) (I : Type) [Fintype I] [DecidableEq I] :
    physicalSpace P (Fintype.card I) ≃ₗ[ℂ] solutionSpace P I where
  toFun := fun ψ => ⟨words ψ.val,(kernel_coeff P ψ.property.1).mp ψ.property.2⟩
  invFun := fun a => ⟨restore a.val,restore_sector a.val,cancels_kernel (restore_cancels a.property)⟩
  left_inv := by
    intro ψ
    apply Subtype.ext
    exact (restore_words (I := I) ψ.val).trans ((sector_iff _ _).mp ψ.property.1)
  right_inv := by
    intro a
    apply Subtype.ext
    have h : CoeffEq P a.val := a.property
    exact words_restore h.symmetric h.repeated
  map_add' := by
    intro x y
    apply Subtype.ext
    funext w
    change words (x.val + y.val) w = words x.val w + words y.val w
    unfold words
    split <;> simp
  map_smul' := by
    intro c x
    apply Subtype.ext
    funext w
    change words (c • x.val) w = c • words x.val w
    unfold words
    split <;> simp

theorem kernelEquiv_apply (P : Patch V E F) [Fintype I] [DecidableEq I]
    (ψ : physicalSpace P (Fintype.card I)) (w : I → E) (inj : Function.Injective w) :
    (kernelEquiv P I ψ).val w = ψ.val (occ w) := distinct_word ψ.val inj

end Kagome.Spin
