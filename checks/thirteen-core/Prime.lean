import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
open Nat
namespace PrimeLog
variable (p : ℕ) [Fact (Nat.Prime p)]
theorem factorial_tail (r : ℕ) :
    (((p+r).factorial / p : ℕ) : ZMod p) = -(r.factorial : ZMod p) := by
  have hp := (Fact.out : Nat.Prime p).pos
  induction r with
  | zero =>
    rw [add_zero,show p.factorial = p * (p-1).factorial by
      conv => lhs; rw [← Nat.sub_add_cancel hp, Nat.factorial_succ, Nat.sub_add_cancel hp]]
    rw [Nat.mul_div_cancel_left _ hp, ZMod.wilsons_lemma]
    simp
  | succ r ih =>
    rw [← Nat.add_assoc, factorial_succ, Nat.mul_div_assoc _ (Nat.dvd_factorial hp (Nat.le_add_right p r)),
      Nat.cast_mul, ih, factorial_succ]
    simp [Nat.cast_add]
end PrimeLog
#print axioms PrimeLog.factorial_tail
