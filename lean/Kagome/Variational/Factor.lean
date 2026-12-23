import Kagome.Variational.Product

/-! Factorization of physical matrix elements, including unnormalized vectors.
A bond for which one factor has both endpoints frozen sees only the other
factor. No condition on the number of flips in either factor is needed. -/
set_option autoImplicit false
namespace Kagome.Variational
open Spin Finset
variable {E : Type} [DecidableEq E] {S T : Finset E} {ψ φ : State E} {i j : E}

theorem Frozen.number_zero (h : Frozen i ψ) : number i ψ = 0 := by
  rw [← lower_raise,Module.End.mul_apply,h.raise_zero,map_zero]

theorem off_raise (a : On S ψ) (b : On T φ) (out : i ∉ T) :
    raise i (join S ψ φ) = join S (raise i ψ) φ := by
  by_cases h : i ∈ S
  · exact join_raise h ψ φ
  rw [((join_on a b).frozen (notMem_union.mpr ⟨h,out⟩)).raise_zero,(a.frozen h).raise_zero]
  funext w
  simp [join]

theorem off_number (a : On S ψ) (b : On T φ) (out : i ∉ T) :
    number i (join S ψ φ) = join S (number i ψ) φ := by
  by_cases h : i ∈ S
  · exact join_number h ψ φ
  rw [((join_on a b).frozen (notMem_union.mpr ⟨h,out⟩)).number_zero,(a.frozen h).number_zero]
  funext w
  simp [join]

variable [Fintype E]

theorem Frozen.interaction_zero (h : Frozen i ψ) (ne : i ≠ j) (Δ : ℝ) :
    bra ψ (interaction Δ i j ψ) = 0 := by
  rw [interaction,LinearMap.add_apply,map_add,h.transverse_zero h ne,
    LinearMap.smul_apply,map_smul,Module.End.mul_apply,number_adjoint,h.number_zero,
    bra_swap (0 : State E),map_zero,map_zero,smul_zero,zero_add]

theorem off_interaction (d : Disjoint S T) (a : On S ψ) (b : On T φ)
    (x : i ∉ T) (y : j ∉ T) (ne : i ≠ j) (Δ : ℝ) :
    bra (join S ψ φ) (interaction Δ i j (join S ψ φ)) =
      bra ψ (interaction Δ i j ψ) * mass φ := by
  rw [interaction_element ne,interaction_element ne,off_raise a b x,off_raise a b y,
    off_number a b x,off_number a b y,bra_join d (a.raise j) b,bra_join d (a.raise i) b,
    bra_join d (a.number i) b,bra_self]
  ring

theorem interaction_join (d : Disjoint S T) (a : On S ψ) (b : On T φ)
    (sep : (i ∉ S ∧ j ∉ S) ∨ (i ∉ T ∧ j ∉ T)) (ne : i ≠ j) (Δ : ℝ) :
    bra (join S ψ φ) (interaction Δ i j (join S ψ φ)) =
      bra ψ (interaction Δ i j ψ) * mass φ + bra φ (interaction Δ i j φ) * mass ψ := by
  rcases sep with ⟨x,y⟩ | ⟨x,y⟩
  · rw [join_comm d a b,off_interaction d.symm b a x y ne,
      (a.frozen x).interaction_zero ne,zero_mul,zero_add]
  · rw [off_interaction d a b x y ne,(b.frozen x).interaction_zero ne,zero_mul,add_zero]

theorem number_join (d : Disjoint S T) (a : On S ψ) (b : On T φ) (i : E) :
    bra (join S ψ φ) (number i (join S ψ φ)) =
      bra ψ (number i ψ) * mass φ + bra φ (number i φ) * mass ψ := by
  by_cases x : i ∈ S
  · have y := disjoint_left.mp d x
    rw [join_number x,bra_join d a b,bra_self,(b.frozen y).number_zero,map_zero,zero_mul,add_zero]
  · rw [join_comm d a b,off_number b a x,bra_join d.symm b a,bra_self,
      (a.frozen x).number_zero,map_zero,zero_mul,zero_add]

end Kagome.Variational
