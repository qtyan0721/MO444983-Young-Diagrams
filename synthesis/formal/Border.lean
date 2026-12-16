import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace T06.Border
open Finset
variable {K : Type*} [Field K]

/-- What survives after signed reflection on paths crossing both thresholds. -/
theorem weight (u v : ℕ) (x : K) :
    x - (if v < u then x else if u < v then -x else 0) =
      (if u < v then 2*x else if u=v then x else 0) := by
  split_ifs <;> first | omega | ring

/-- One update of the integer certificate, reduced in any field.
    No division by any leading principal minor is used. -/
theorem extend (n : ℕ) (B : ℕ → ℕ → K) (S : ℕ → K) (P : K)
    (upper : ∀ i < n, B n i = 0)
    (prev : ∀ j < n, ∑ i ∈ range n, S i * B i j = P) :
    let e := P - ∑ i ∈ range n, S i * B i n
    let R := fun i => if i = n then e else B n n * S i
    ∀ j < n+1, ∑ i ∈ range (n+1), R i * B i j = P * B n n := by
  intro e R j hj
  rw [sum_range_succ]
  have old : ∑ i ∈ range n, R i * B i j = B n n * ∑ i ∈ range n, S i * B i j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have h : i ≠ n := (mem_range.mp hi).ne
    simp only [R, if_neg h, mul_assoc]
  rw [old, show R n = e from if_pos rfl]
  by_cases h : j = n
  · subst j
    unfold e
    ring
  · rw [upper j (by omega), prev j (by omega)]
    ring

/-- Kill a possible last nonzero coordinate, even at a singular prime. -/
theorem eliminate (n : ℕ) (B : ℕ → ℕ → K) (S v : ℕ → K) (P : K)
    (prev : ∀ j < n, ∑ i ∈ range n, S i * B i j = P)
    (rows : ∀ i < n, (∑ j ∈ range n, B i j * v j) + B i n * v n = 0)
    (last : B n n * v n = 0)
    (total : (∑ j ∈ range n, v j) + v n = 0)
    (test : B n n ≠ 0 ∨ P - ∑ i ∈ range n, S i * B i n ≠ 0) :
    v n = 0 := by
  rcases test with h|h
  · exact (mul_eq_zero.mp last).resolve_left h
  have e : ∑ i ∈ range n, S i * ((∑ j ∈ range n, B i j * v j) + B i n * v n) = 0 := by
    exact sum_eq_zero fun i hi => by rw [rows i (mem_range.mp hi), mul_zero]
  simp only [mul_add, sum_add_distrib, mul_sum, ← mul_assoc] at e
  rw [sum_comm] at e
  have key : (∑ j ∈ range n, ∑ i ∈ range n, S i * B i j * v j) =
      P * ∑ j ∈ range n, v j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [← sum_mul, prev j (mem_range.mp hj)]
  rw [key, ← sum_mul] at e
  apply (mul_eq_zero.mp (show (P - ∑ i ∈ range n, S i * B i n)*v n=0 from
    by linear_combination P * total - e)).resolve_left h

theorem central (x y z u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (e : x+u*y=0) (f : z*(x+u*y)+v*x=0) : x=0 ∧ y=0 := by
  rw [e, mul_zero, zero_add] at f
  have a := (mul_eq_zero.mp f).resolve_left hv
  rw [a,zero_add] at e
  exact ⟨a, (mul_eq_zero.mp e).resolve_left hu⟩

#print axioms weight
#print axioms extend
#print axioms eliminate
#print axioms central
end T06.Border
