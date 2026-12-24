import Kagome.Certificate.Order

/-! Small public examples using the actual 29-site witness. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option Elab.async false

namespace Kagome.Local29.Examples
open Variational

/-- Zero-based site labels. No out-of-range fallback. -/
def site (i : Fin 29) : Site :=
  positions.get ⟨i.val,by change i.val < 29; exact i.isLt⟩

/-- The leading zero has an index, while adjacent occupations do not. -/
example : present positions witness {site 0,site 2,site 4,site 6,site 8} = true ∧
    indexOfWord positions witness {site 0,site 2,site 4,site 6,site 8} = 0 ∧
    amplitudes {site 0,site 2,site 4,site 6,site 8} = 0 := by decide +kernel

example : present positions witness {site 0,site 1,site 4,site 6,site 8} = false := by
  decide +kernel

/-- One nonzero hopping term on (3,4). Both amplitudes share these spectators. -/
def spectators : Word := {site 0,site 6,site 8,site 13}

example : indexOfWord positions witness (insert (site 3) spectators) = 999 ∧
    indexOfWord positions witness (insert (site 4) spectators) = 1961 ∧
    removed amplitudes (site 3) spectators = -1 ∧
    removed amplitudes (site 4) spectators = 3 := by decide +kernel

/-- Every offset strictly above the certified quotient already loses in finite volume. -/
example (n : ℕ) (Δ μ : ℝ) (h : 5967139367 / 19423135533 < μ) :
    difference n Δ μ < 0 := by
  let d := side_three n
  have b := certificate_block (by norm_num) certified Δ n 0
  obtain ⟨_,p⟩ := packed (Δ:=Δ) (ε:=quotient Δ 19423135533 (-91148538298) 0)
    (hue d) (hue_ex d) (hue_ey d) {0} (by simp) (by simp)
    (fun x _ => four_centers (side_big n) x) (by simpa using b)
  refine (variational μ p).trans_lt ?_
  rw [Finset.card_singleton,Nat.cast_one,one_mul,sub_neg]
  norm_num [quotient] at h ⊢
  exact h

/-- At one block per 36 spins the energy gain per site persists along even sides. -/
example (n : ℕ) (even : 2 ∣ side n) (Δ μ : ℝ) :
    difference n Δ μ / volume n ≤ (5967139367 / 19423135533 - μ) / 36 := by
  have h := even_bound n even (fun x _ => certificate_block (by norm_num) certified Δ n x) μ
  norm_num [quotient] at h ⊢
  exact h

end Kagome.Local29.Examples
