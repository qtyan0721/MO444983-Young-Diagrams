import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
namespace YoungMomentRecovery

private theorem staircase (m : ℕ) :
    2 * (∑ i ∈ range m, (m-i)) = m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [mul_add, ih]
    ring

/-- If the cost of comparison with every square exceeded b, the diagram
    would have area at least twice (b+1)^2. -/
theorem small_square (n d b : ℕ) (tail : ℕ → ℕ)
    (h0 : tail 0 = 2*d)
    (area : d + (∑ i ∈ range (2*b+1), tail (i+1)) ≤ n)
    (hn : n < 2*(b+1)^2) :
    ∃ t ≤ 2*b+1, tail t + t ≤ d+b := by
  by_contra! h
  have hd : b < d := by have := h 0 (by omega); omega
  have hle : (∑ i ∈ range (2*b+1), (2*b+1-i)) ≤
      ∑ i ∈ range (2*b+1), tail (i+1) := by
    apply sum_le_sum
    intro i hi
    have := h (i+1) (mem_range.mp hi)
    omega
  have st := staircase (2*b+1)
  nlinarith

/-- At most two signed positions at each half-integral radius. -/
theorem cost_of_support (n k : ℕ) (tail : ℕ → ℕ)
    (hc : ∀ i < k, 2*k ≤ tail (i+1)+2*(i+1))
    (area : k + (∑ i ∈ range k, tail (i+1)) ≤ 2*n) :
    k^2 ≤ 2*n := by
  have hle2 : (∑ i ∈ range k, 2*(k-i)) ≤ ∑ i ∈ range k, (tail (i+1)+2) := by
    apply sum_le_sum
    intro i hi
    have := hc i (mem_range.mp hi)
    omega
  rw [← mul_sum, staircase, sum_add_distrib, sum_const, card_range] at hle2
  simp only [nsmul_eq_mul, Nat.cast_id] at hle2
  nlinarith
#print axioms small_square
#print axioms cost_of_support
end YoungMomentRecovery
