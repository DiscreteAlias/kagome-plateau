import Kagome.Spin.Operators
import Mathlib.Data.Fintype.Prod

/-! A subsystem is any injection on spin labels. A slice is an unnormalized
amplitude vector. No factorization or postselection assumption occurs. -/
set_option autoImplicit false
namespace Kagome.Projection
open Kagome.Spin Finset
open scoped ComplexConjugate

variable {E W : Type} [DecidableEq W] (i : E ↪ W)

abbrev Exterior := {t : Finset W // ∀ e, i e ∉ t}

def joinWord (t : Exterior i) (s : Finset E) : Finset W := s.map i ∪ t.val

theorem mem_join (t : Exterior i) (s : Finset E) (e : E) :
    i e ∈ joinWord i t s ↔ e ∈ s := by
  simp [joinWord,t.property e]

variable [Fintype E]

def inside (w : Finset W) : Finset E := univ.filter fun e => i e ∈ w

def outside (w : Finset W) : Exterior i :=
  ⟨w \ univ.map i, fun e => by simp⟩

theorem inside_join (t : Exterior i) (s : Finset E) : inside i (joinWord i t s) = s := by
  ext e
  simp [inside,mem_join]

theorem outside_join (t : Exterior i) (s : Finset E) : outside i (joinWord i t s) = t := by
  apply Subtype.ext
  ext w
  by_cases h : ∃ e, i e = w
  · obtain ⟨e,rfl⟩ := h
    simp [outside,t.property e]
  · have hx : ∀ e, i e ≠ w := not_exists.mp h
    simp [outside,joinWord,mem_map,hx]

theorem join_split (w : Finset W) : joinWord i (outside i w) (inside i w) = w := by
  ext x
  by_cases h : ∃ e, i e = x
  · obtain ⟨e,rfl⟩ := h
    simp [mem_join,inside]
  · have hx : ∀ e, i e ≠ x := not_exists.mp h
    simp [outside,joinWord,mem_map,hx]

def wordEquiv : Exterior i × Finset E ≃ Finset W where
  toFun p := joinWord i p.1 p.2
  invFun w := (outside i w,inside i w)
  left_inv := by rintro ⟨t,s⟩; simp only [outside_join,inside_join]
  right_inv := join_split i

noncomputable def slice (t : Exterior i) : State W →ₗ[ℂ] State E where
  toFun ψ s := ψ (joinWord i t s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype E] in
theorem slice_apply (t : Exterior i) (ψ : State W) (s : Finset E) :
    slice i t ψ s = ψ (joinWord i t s) := rfl

theorem slice_ext {ψ φ : State W} (h : ∀ t, slice i t ψ = slice i t φ) : ψ = φ := by
  funext w
  simpa only [slice_apply,join_split] using congrFun (h (outside i w)) (inside i w)

/-- In the subset basis this is A tensored with the exterior identity. -/
noncomputable def extendOp (A : Op E) : Op W where
  toFun ψ w := A (slice i (outside i w) ψ) (inside i w)
  map_add' _ _ := by funext w; simp
  map_smul' _ _ := by funext w; simp

theorem extend_apply (A : Op E) (ψ : State W) (w : Finset W) :
    extendOp i A ψ w = A (slice i (outside i w) ψ) (inside i w) := rfl

theorem slice_extend (t : Exterior i) (A : Op E) (ψ : State W) :
    slice i t (extendOp i A ψ) = A (slice i t ψ) := by
  funext s
  rw [slice_apply,extend_apply,inside_join,outside_join]

variable [Fintype W]

theorem split_sum {R : Type} [AddCommMonoid R] (f : Finset W → R) :
    ∑ w, f w = ∑ t : Exterior i, ∑ s : Finset E, f (joinWord i t s) := by
  rw [← Equiv.sum_comp (wordEquiv i) f,Fintype.sum_prod_type]
  rfl

theorem split_mass (ψ : State W) : mass ψ = ∑ t, mass (slice i t ψ) :=
  split_sum i (fun w => Complex.normSq (ψ w))

theorem split_bra (ψ φ : State W) : bra ψ φ = ∑ t, bra (slice i t ψ) (slice i t φ) :=
  split_sum i (fun w => conj (ψ w) * φ w)

theorem extend_hermitian {A : Op E} (h : Hermitian A) : Hermitian (extendOp i A) := by
  intro ψ φ
  rw [split_bra i,split_bra i (extendOp i A ψ)]
  exact sum_congr rfl (fun t _ => by rw [slice_extend,slice_extend,h])

end Kagome.Projection
