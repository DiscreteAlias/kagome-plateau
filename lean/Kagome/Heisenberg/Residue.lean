import Kagome.Heisenberg.Fast
import Kagome.Certificate.Semantics
import Mathlib.Data.Int.ModEq

/-! Correctness of the natural-number evaluator, before recovering signs.
Only the residue at the root is used. The intermediate sums and products
are arbitrary-precision natural numbers. -/
set_option autoImplicit false
namespace Kagome.Isotropic
open Kagome.Local29

theorem encode_eq (a : ℤ) : (encode a : ℤ) ≡ a [ZMOD (radix : ℤ)] := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    change Int.ModEq 18446744073709551616
      ((18446744073709551615 - n % 18446744073709551616 : ℕ) : ℤ) (Int.negSucc n)
    unfold Int.ModEq
    omega

theorem product_eq (t u : Tree) :
    (product t u : ℤ) ≡ contract [] t u [ZMOD (radix : ℤ)] := by
  cases t <;> cases u <;> try rfl
  case value.value a b =>
    change ((encode a * encode b : ℕ) : ℤ) ≡ a * b [ZMOD (radix : ℤ)]
    rw [Int.natCast_mul]
    exact (encode_eq a).mul (encode_eq b)

theorem cross_eq (xs : List Gate) (t u : Tree) :
    (cross xs t u : ℤ) ≡ contract xs t u [ZMOD (radix : ℤ)] := by
  induction xs generalizing t u with
  | nil => exact product_eq t u
  | cons x xs ih =>
    cases t <;> cases u <;> try rfl
    case fork.fork a b c d =>
      cases x with
      | free =>
        change ((cross xs a c + cross xs b d : ℕ) : ℤ) ≡
          contract xs a c + contract xs b d [ZMOD (radix : ℤ)]
        rw [Int.natCast_add]
        exact (ih a c).add (ih b d)
      | left => exact ih b c
      | right => exact ih a d
      | both => exact ih b d
    all_goals cases x <;> rfl

theorem twin_eq (xs : List Gate) (t : Tree) : twin xs t = cross xs t t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> cases t <;> try rfl
    · rename_i a b
      exact congrArg₂ Nat.add (ih a) (ih b)
    · rename_i a b
      exact ih b

theorem residue (xs : List Gate) (t : Tree) :
    ((twin xs t % radix : ℕ) : ℤ) = score xs t % (radix : ℤ) := by
  rw [Int.natCast_emod,twin_eq]
  exact (cross_eq xs t t).eq

end Kagome.Isotropic
