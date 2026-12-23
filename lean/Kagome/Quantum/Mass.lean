import Kagome.Quantum.Volume
import Kagome.Quantum.Budget

/-! Sum the quantum estimate on physical amplitude groups. Leakage uses
disjoint words. Energy uses distinct triangle and exterior labels. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Quantum
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Guide Kagome.Spin

open Kagome.Triangle
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {u v : T} {p : Paint u v} {y : T} {a b : Hue} {t r : ℕ}
  (ψ : State (Site T))

noncomputable def prob (S : Finset (Finset (Site T))) : ℝ :=
  ∑ w ∈ S, Complex.normSq (ψ w)

noncomputable def failedMass (p : Paint u v) (ψ : State (Site T)) (y : T) (r : ℕ) : ℝ :=
  prob ψ (marked fun w => Failed p w y r)

theorem leakage :
    (∑ g : Root p y t r a b, ∑ c : Word (nfree g), Complex.normSq (ψ (embed g c))) ≤
      failedMass p ψ y r := by
  let f := fun w : Finset (Site T) => Complex.normSq (ψ w)
  calc
    _ = ∑ z : Bundle p y t r a b, f (realize z) :=
      (Fintype.sum_sigma (fun z : Bundle p y t r a b => f (realize z))).symm
    _ = ∑ w ∈ (univ : Finset (Bundle p y t r a b)).image realize, f w :=
      (sum_image unique_word.injOn).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Complex.normSq_nonneg _)
      intro w hw
      obtain ⟨⟨g,c⟩,_,rfl⟩ := mem_image.mp hw
      exact (mem_marked _ _).mpr (remains g c)

noncomputable def fee (z : Entry p y t r a b) : ℝ :=
  6 / (nfree z.1 : ℝ) * (Triangle.weight z.2.2 * row ψ (label z).1 (label z).2)

theorem sum_fee :
    (∑ g : Root p y t r a b, 6 / (nfree g : ℝ) *
        ∑ i, ∑ c, charge (ψ ∘ embed g) i c) =
      ∑ z ∈ entries p y t r a b, fee ψ z := by
  rw [entries,sum_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro g _
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  change _ = if c i = 0 then fee ψ ⟨g,i,c⟩ else 0
  by_cases h : c i = 0
  · rw [if_pos h,physical_charge g i c ψ h]
    rfl
  rw [if_neg h,charge,if_neg h,mul_zero]

theorem group_sum {j : ℕ} (ht : t = scale j) :
    prob ψ (targets p y t r a b) ≤
      (∑ z ∈ entries p y t r a b, fee ψ z) + tail j * failedMass p ψ y r := by
  have per (g : Root p y t r a b) :
      Complex.normSq (ψ g.val) ≤ 6 / (nfree g : ℝ) *
        (∑ i, ∑ c, charge (ψ ∘ embed g) i c) +
          tail j * ∑ c, Complex.normSq (ψ (embed g c)) := by
    have h := groupBound (j:=j) (ψ ∘ embed g) (ht ▸ (sufficient g).2)
    simpa only [Function.comp_apply,base_word] using h
  unfold prob
  rw [← sum_coe_sort]
  apply le_trans (sum_le_sum (fun g _ => per g))
  rw [sum_add_distrib,sum_fee,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (leakage ψ) (by unfold tail; positivity))

theorem fees_le (C : T → Finset (Site T) → ℝ)
    (pos : ∀ z s, 0 ≤ C z s)
    (paid : ∀ (g : Root p y t r a b) (i : Fin (nfree g)) (c : Word (nfree g)),
      Triangle.weight c ≤ C (anchor g i) (rest g c i)) :
    (∑ z ∈ entries p y t r a b, fee ψ z) ≤
      36 / vol u v (t/8) * ∑ z ∈ ball u v y (t/4), ∑ s, C z s * row ψ z s := by
  let cost := fun d : T × Finset (Site T) => C d.1 d.2 * row ψ d.1 d.2
  let S := entries p y t r a b
  have sub : S.image label ⊆ ball u v y (t/4) ×ˢ univ := by
    intro d hd
    obtain ⟨⟨g,i,c⟩,_,rfl⟩ := mem_image.mp hd
    exact mem_product.mpr ⟨(mem_ball _ _ _ _ _).mpr (old_spec g i).2.2,mem_univ _⟩
  have cp (d : T × Finset (Site T)) : 0 ≤ cost d :=
    mul_nonneg (pos _ _) (row_pos _ _ _)
  have vp := vol_pos u v (t/8)
  calc
    _ ≤ ∑ z ∈ S, 36 / vol u v (t/8) * cost (label z) := by
      apply sum_le_sum
      rintro ⟨g,i,c⟩ _
      exact mul_le_mul (fee_le g) (mul_le_mul_of_nonneg_right (paid g i c) (row_pos _ _ _))
        (mul_nonneg (by unfold Triangle.weight; positivity) (row_pos _ _ _)) (by positivity)
    _ = 36 / vol u v (t/8) * ∑ d ∈ S.image label, cost d := by
      rw [← mul_sum,sum_image entry_inj]
    _ ≤ 36 / vol u v (t/8) * ∑ d ∈ ball u v y (t/4) ×ˢ univ, cost d :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => cp _)) (by positivity)
    _ = _ := by rw [sum_product]

theorem center_estimate {j : ℕ} (ht : t = scale j)
    (C : T → Finset (Site T) → ℝ)
    (pos : ∀ z s, 0 ≤ C z s)
    (paid : ∀ (g : Root p y t r a b) (i : Fin (nfree g)) (c : Word (nfree g)),
      Triangle.weight c ≤ C (anchor g i) (rest g c i)) :
    prob ψ (targets p y t r a b) ≤
      36 / vol u v (t/8) * (∑ z ∈ ball u v y (t/4), ∑ s, C z s * row ψ z s) +
        tail j * failedMass p ψ y r :=
  (group_sum ψ ht).trans (add_le_add (fees_le ψ C pos paid) le_rfl)

end Kagome.Quantum
