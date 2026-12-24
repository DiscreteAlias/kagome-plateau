import Kagome.Heisenberg.Result

/-! Review examples using the actual full-sector amplitudes. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false

namespace Kagome.Isotropic.Examples
open Kagome.Variational
open Kagome.Local29 (Site positions present indexOfWord)

/-- Zero-based indices in the 29-site coordinate list. -/
def site (i : Fin 29) : Site :=
  positions.get ⟨i.val,by change i.val < 29; exact i.isLt⟩

/-- The first word is present even though its amplitude is zero. -/
example : present positions stateTree {site 0,site 1,site 2,site 3,site 4} = true ∧
    indexOfWord positions stateTree {site 0,site 1,site 2,site 3,site 4} = 0 ∧
    amplitudes {site 0,site 1,site 2,site 3,site 4} = 0 := by decide +kernel

/-- Unlike the nonadjacent vector, two neighbours can contribute to P. -/
def pairWord : Word := {site 0,site 1,site 6,site 8,site 18}

example : indexOfWord positions stateTree pairWord = 1184 ∧
    coeff5 amplitudes pairWord = 133 ∧
    occupied amplitudes (site 0) pairWord * occupied amplitudes (site 1) pairWord = 17689 :=
  by decide +kernel

/-- One swap on the same bond. Count a single product for these four spectators. -/
def rest : Word := {site 2,site 3,site 6,site 13}

example : indexOfWord positions stateTree (insert (site 0) rest) = 2978 ∧
    indexOfWord positions stateTree (insert (site 1) rest) = 20528 ∧
    removed amplitudes (site 0) rest = 5 ∧ removed amplitudes (site 1) rest = 2 :=
  by decide +kernel

example (n : ℕ) : difference n 1 (210/1000) < 0 :=
  finite_gain n (heisenberg_upper n).2

example (n : ℕ) (even : 2 ∣ side n) :
    difference n 1 (210/1000) / volume n < 0 := by
  apply (density_gain n even _).trans_lt
  norm_num

example (n : ℕ) : finiteWidth n 0 < 210/1000 :=
  (le_max_left _ _).trans_lt (easy_plane (by norm_num : -(1/2 : ℝ) ≤ 0) (by norm_num) n)

end Kagome.Isotropic.Examples
