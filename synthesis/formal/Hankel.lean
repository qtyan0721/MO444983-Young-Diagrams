import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
open Finset
namespace Support
def moment {α : Type} (s : Finset α) (x ε : α → ℚ) (k : ℕ) :=
  ∑ a ∈ s, ε a * x a ^ k

theorem gram {α : Type} (s : Finset α) (x ε : α → ℚ) (m : ℕ) (v : ℕ → ℚ) :
    (∑ i ∈ range m, ∑ j ∈ range m, v i * v j * moment s x ε (i+j+1)) =
    ∑ a ∈ s, (ε a * x a) * (∑ i ∈ range m, v i * x a ^ i)^2 := by
  simp only [moment, mul_sum, sq, sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add, pow_add]
  ring

theorem psd {α : Type} (s : Finset α) (x ε : α → ℚ) (m : ℕ) (v : ℕ → ℚ)
    (h : ∀ a ∈ s, 0 ≤ ε a * x a) :
    0 ≤ ∑ i ∈ range m, ∑ j ∈ range m, v i * v j * moment s x ε (i+j+1) := by
  rw [gram]
  exact sum_nonneg fun a ha => mul_nonneg (h a ha) (sq_nonneg _)
end Support
#print axioms Support.gram
#print axioms Support.psd

namespace Support
/-- A zero Hankel quadratic form detects exactly the polynomials
    that vanish at every point carrying positive mass. -/
theorem kernel_iff {α : Type} (s : Finset α) (x ε : α → ℚ) (m : ℕ) (v : ℕ → ℚ)
    (h : ∀ a ∈ s, 0 < ε a * x a) :
    (∑ i ∈ range m, ∑ j ∈ range m, v i * v j * moment s x ε (i+j+1)) = 0 ↔
    ∀ a ∈ s, (∑ i ∈ range m, v i * x a ^ i) = 0 := by
  rw [gram, sum_eq_zero_iff_of_nonneg (fun a ha => mul_nonneg (h a ha).le (sq_nonneg _))]
  constructor
  · intro e a ha
    have r := (mul_eq_zero.mp (e a ha)).resolve_left (h a ha).ne'
    rw [sq] at r
    exact (mul_eq_zero.mp r).elim id id
  · intro e a ha
    rw [e a ha, zero_pow (by decide : 2 ≠ 0), mul_zero]

/-- A singular leading form forces every later recurrence, including moment zero. -/
theorem recurrence {α : Type} (s : Finset α) (x ε : α → ℚ) (m : ℕ) (v : ℕ → ℚ)
    (h : ∀ a ∈ s, 0 < ε a * x a)
    (hv : (∑ i ∈ range m, ∑ j ∈ range m, v i * v j * moment s x ε (i+j+1)) = 0)
    (k : ℕ) :
    (∑ i ∈ range m, v i * moment s x ε (i+k)) = 0 := by
  have vanish := (kernel_iff s x ε m v h).mp hv
  simp only [moment, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun a ha => ?_
  calc
    _ = (ε a * x a ^ k) * ∑ i ∈ range m, v i * x a ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_add]
      ring
    _ = 0 := by rw [vanish a ha, mul_zero]
end Support
#print axioms Support.kernel_iff
#print axioms Support.recurrence
