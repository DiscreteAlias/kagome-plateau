import Kagome.Heisenberg.Fast
import Kagome.Certificate.Semantics

/-! The input tree has all five-subsets in the chart, including signed
amplitudes that happen to vanish. The same traversal bounds the absolute
values of the entries. -/
set_option autoImplicit false
namespace Kagome.Isotropic
open Kagome.Local29

/-- n sites still unread and k sites already chosen. -/
noncomputable def scan : Tree → ℕ → ℕ → Bool
  | .absent, n, k => decide (5 < k ∨ k+n < 5)
  | .value a, n, k => (n == 0) && (k == 5) && decide (-4096 ≤ a ∧ a ≤ 4096)
  | .fork l r, n, k => (n != 0) && scan l (n-1) k && scan r (n-1) (k+1)

/-- The norm traversal only uses equal choices. -/
noncomputable def square (n : ℕ) (t : Tree) : ℕ :=
  twin (List.replicate n .free) t % radix

def splitNode : Tree → Bool
  | .fork _ _ => true
  | _ => false

/-- Each check covers one contiguous block of the high-first ordering.
The number of leaves and the squared norm are read independently. -/
structure Chunk (t : Tree) (n k c d : ℕ) : Prop where
  valid : scan t n k = true
  count : leafCount t = c
  norm : square n t = d

theorem join (t : Tree) {n k a b c d : ℕ} (split : splitNode t = true)
    (lo : Chunk (child false t) n k a b) (hi : Chunk (child true t) n (k+1) c d) :
    Chunk t (n+1) k (a+c) ((b+d) % radix) := by
  cases t with
  | absent | value => contradiction
  | fork l r =>
    change Chunk l n k a b at lo
    change Chunk r n (k+1) c d at hi
    refine ⟨?_,?_,?_⟩
    · simp [scan,lo.valid,hi.valid]
    · change leafCount l + leafCount r = a + c
      rw [lo.count,hi.count]
    · rw [←lo.norm,←hi.norm,square,square,square,List.replicate_succ,twin]
      exact Nat.add_mod _ _ _

theorem scan_weight {t : Tree} {n k : ℕ} (a : scan t n k = true) : five t k = true := by
  induction t generalizing n k with
  | absent => rfl
  | value z =>
    simp only [scan,Bool.and_eq_true] at a
    exact a.1.2
  | fork l r ih jh =>
    simp only [scan,Bool.and_eq_true] at a
    exact Bool.and_eq_true _ _ |>.mpr ⟨ih a.1.2,jh a.2⟩

end Kagome.Isotropic
