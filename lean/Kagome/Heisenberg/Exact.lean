import Kagome.Heisenberg.Scan
import Kagome.Heisenberg.Residue

/-! Lifting residues to exact signed integer sums. With 29 binary choices
and magnitudes at most 4096 the sum of absolute products is at most
2^29 * 4096^2 = 2^53. Two integers in this interval cannot be distinct
and congruent modulo 2^64. -/
set_option autoImplicit false
namespace Kagome.Isotropic
open Kagome.Local29

noncomputable def Bounded : Tree → Prop
  | .absent => True
  | .value a => a.natAbs ≤ 4096
  | .fork l r => Bounded l ∧ Bounded r

theorem scan_bound {t : Tree} {n k : ℕ} (h : scan t n k = true) : Bounded t := by
  induction t generalizing n k with
  | absent => exact True.intro
  | value a =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    change a.natAbs ≤ 4096
    omega
  | fork l r ih jh =>
    simp only [scan,Bool.and_eq_true] at h
    exact And.intro (ih h.1.2) (jh h.2)

theorem terminal_bound {t : Tree} (h : Bounded t) : (terminal t).natAbs ≤ 4096 := by
  cases t <;> first | exact h | exact Nat.zero_le _

theorem magnitude (xs : List Gate) {t u : Tree} (a : Bounded t) (b : Bounded u) :
    (contract xs t u).natAbs ≤ 2^xs.length * (4096 * 4096) := by
  induction xs generalizing t u with
  | nil =>
    rw [contract_nil,Int.natAbs_mul]
    simpa using Nat.mul_le_mul (terminal_bound a) (terminal_bound b)
  | cons x xs ih =>
    rw [List.length_cons,Nat.pow_succ, Nat.mul_comm _ 2,Nat.mul_assoc, two_mul]
    cases t <;> cases u <;> try exact Nat.zero_le _
    case fork.fork l r s p =>
      rw [Bounded] at a b
      cases x with
      | free => exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih a.1 b.1) (ih a.2 b.2))
      | left => exact (ih a.2 b.1).trans (Nat.le_add_right _ _)
      | right => exact (ih a.1 b.2).trans (Nat.le_add_right _ _)
      | both => exact (ih a.2 b.2).trans (Nat.le_add_right _ _)

theorem lift_residue {a b : ℤ}
    (aSmall : a.natAbs ≤ 9007199254740992)
    (bSmall : b.natAbs ≤ 9007199254740992)
    (eq : a % (radix : ℤ) = b % (radix : ℤ)) : a = b := by
  change a % 18446744073709551616 = b % 18446744073709551616 at eq
  omega

theorem signed {t : Tree} (a : Bounded t) {xs : List Gate} {m : ℕ}
    (raw : twin xs t % radix = m) (z : ℤ) (len : xs.length = 29)
    (small : z.natAbs ≤ 9007199254740992) (target : (m : ℤ) = z % (radix : ℤ)) :
    score xs t = z := by
  refine lift_residue ?_ small ?_
  · change (contract xs t t).natAbs ≤ 9007199254740992
    have h := magnitude xs a a
    rw [len] at h
    exact h
  · rw [←residue,raw,target]

end Kagome.Isotropic
