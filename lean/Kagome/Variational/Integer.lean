import Kagome.Variational.Transfer

/-! An integer certificate for the local input. The amplitudes are zero
outside the patch or outside the five-flip sector by construction.
A hopping sum runs over four spectators and counts the swap only once. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Finset Spin
open Plateau (Cells Spins first second third)
open scoped ComplexConjugate

abbrev Word := Finset (Spins Plane)
abbrev Coeff := Word → ℤ

def coeff5 (c : Coeff) (w : Word) : ℤ := if w ⊆ patch29 ∧ w.card = 5 then c w else 0
noncomputable def vector5 (c : Coeff) : PatchState := fun w => (coeff5 c w : ℂ)
def removed (c : Coeff) (i : Spins Plane) (w : Word) : ℤ :=
  if i ∈ w then 0 else coeff5 c (insert i w)
def occupied (c : Coeff) (i : Spins Plane) (w : Word) : ℤ :=
  if i ∈ w then coeff5 c w else 0

noncomputable def intD (c : Coeff) : ℤ :=
  ∑ w ∈ patch29.powersetCard 5, coeff5 c w * coeff5 c w

noncomputable def swapSum (c : Coeff) (i j : Spins Plane) : ℤ :=
  ∑ w ∈ patch29.powersetCard 4, removed c i w * removed c j w

noncomputable def pairSum (c : Coeff) (i j : Spins Plane) : ℤ :=
  ∑ w ∈ patch29.powersetCard 5, occupied c i w * occupied c j w

noncomputable def intFace (z : Spins Plane → Spins Plane → ℤ) (f : Cells Plane) :=
  z (first northStep f) (second eastStep f) + z (second eastStep f) (third f) +
    z (third f) (first northStep f)

noncomputable def intT (c : Coeff) : ℤ := ∑ f ∈ faces29, intFace (swapSum c) f
noncomputable def intP (c : Coeff) : ℤ := ∑ f ∈ faces29, intFace (pairSum c) f

variable (c : Coeff)

theorem vector_on : On patch29 (vector5 c) := by
  intro w h
  by_contra out
  exact h (by simp [vector5,coeff5,out])

theorem vector_sector : Sector 5 (vector5 c) := by
  intro w h
  simp [vector5,coeff5,h]

theorem int_bra (r t : Coeff) (k : ℕ) (s : ∀ w, w.card ≠ k → r w = 0) :
    localBra patch29 (fun w => (r w : ℂ)) (fun w => (t w : ℂ)) =
      ((∑ w ∈ patch29.powersetCard k, r w * t w : ℤ) : ℂ) := by
  rw [localBra,Int.cast_sum]
  have sub : patch29.powersetCard k ⊆ patch29.powerset :=
    fun _ m => mem_powerset.mpr (mem_powersetCard.mp m).1
  rw [← sum_subset sub]
  · apply sum_congr rfl
    intro w _
    simp
  · intro w h o
    have z := s w (fun e => o (mem_powersetCard.mpr ⟨mem_powerset.mp h,e⟩))
    simp [z]

theorem int_mass : weightD patch29 (vector5 c) = (intD c : ℝ) := by
  unfold weightD vector5
  rw [int_bra (coeff5 c) (coeff5 c) 5 (by intro w h; simp [coeff5,h]),Complex.intCast_re]
  rfl

theorem int_hop (i j : Spins Plane) :
    localBra patch29 (raise i (vector5 c)) (raise j (vector5 c)) = (swapSum c i j : ℂ) := by
  have e (l : Spins Plane) : raise l (vector5 c) = fun w => (removed c l w : ℂ) := by
    funext w
    by_cases m : l ∈ w <;> simp [raise_apply,removed,m,vector5]
  rw [e,e,swapSum]
  apply int_bra
  intro w h
  rw [removed]
  split
  · rfl
  · rename_i m
    have bad : (insert i w).card ≠ 5 := by rw [card_insert_of_notMem m]; omega
    simp [coeff5,bad]

theorem int_pair (i j : Spins Plane) :
    localBra patch29 (number i (vector5 c)) (number j (vector5 c)) = (pairSum c i j : ℂ) := by
  have e (l : Spins Plane) : number l (vector5 c) = fun w => (occupied c l w : ℂ) := by
    funext w
    by_cases m : l ∈ w <;> simp [number_apply,occupied,m,vector5]
  rw [e,e,pairSum]
  apply int_bra
  intro w h
  simp [occupied,coeff5,h]

theorem int_bond (Δ : ℝ) (i j : Spins Plane) :
    localBond patch29 (vector5 c) Δ i j = (swapSum c i j : ℝ) + Δ * pairSum c i j := by
  have symm : swapSum c j i = swapSum c i j := by
    apply sum_congr rfl
    intro w _
    exact mul_comm _ _
  rw [localBond,int_hop,int_hop,int_pair,symm,
    show (1/2:ℂ) * ((swapSum c i j:ℂ) + (swapSum c i j:ℂ)) = (swapSum c i j:ℂ) by ring,
    Complex.add_re,Complex.re_ofReal_mul,Complex.intCast_re,Complex.intCast_re]

theorem int_energy (Δ : ℝ) :
    patchValue (vector5 c) Δ = (intT c:ℝ) + Δ * intP c := by
  rw [patchValue,intT,intP,Int.cast_sum,Int.cast_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  simp only [faceValue,int_bond,intFace,Int.cast_add]
  ring

end Kagome.Variational
