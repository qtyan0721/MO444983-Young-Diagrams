import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
The arithmetic obstruction to the coincident first differences at an odd prime.
The exterior-algebra formula giving the two leading terms is a separate argument.
-/
namespace CoreCollision
open Finset
variable {p : ℕ} [Fact p.Prime]

def moment (e : ZMod p → ZMod p) (k : ℕ) := ∑ x, e x * x ^ k

theorem kernel (x y : ZMod p) :
    (∑ i ∈ range p, x ^ i * y ^ (p - 1 - i)) = if x = y then 0 else 1 := by
  split
  · next h => subst y; rw [geom_sum₂_self]; simp
  · next h =>
      apply mul_right_cancel₀ (sub_ne_zero.mpr h)
      rw [(Commute.all x y).geom_sum₂_mul, ZMod.pow_card, ZMod.pow_card, one_mul]

theorem convolution (e f : ZMod p → ZMod p) :
    (∑ k ∈ range p, moment e k * moment f (p-1-k)) =
      (∑ x, e x) * (∑ y, f y) - ∑ x, e x * f x := by
  calc
    _ = ∑ k ∈ range p, ∑ x, ∑ y, e x * f y * (x^k * y^(p-1-k)) := by
      simp only [moment, sum_mul]
      simp only [mul_sum]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
    _ = ∑ x, ∑ y, e x * f y * (if x = y then 0 else 1) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← mul_sum, kernel]
    _ = _ := by
      rw [sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      calc
        _ = ∑ y, (e x * f y - (if x = y then e x * f y else 0)) := by
          apply sum_congr rfl
          intro y _
          by_cases h : x = y <;> simp [h]
        _ = _ := by rw [sum_sub_distrib]; simp

theorem complementary (e f : ZMod p → ZMod p) (i j : ℕ) (hi : 0 < i)
    (top : i+j=p-1) (he : ∀ k < i, moment e k = 0) (hf : ∀ k < j, moment f k = 0) :
    (∑ x, e x * f x) = -(moment e i * moment f j) := by
  have h0 : ∑ x, e x = 0 := by simpa [moment] using he 0 hi
  have h := convolution e f
  rw [h0, zero_mul, zero_sub, sum_eq_single_of_mem i (mem_range.mpr (by omega)),
    show p-1-i = j by omega] at h
  · rw [h, neg_neg]
  · intro k hmem hk
    have hklt := mem_range.mp hmem
    rcases lt_or_gt_of_ne hk with hlt|hgt
    · rw [he k hlt, zero_mul]
    · rw [hf _ (by omega), mul_zero]

theorem no_cancellation (e f : ZMod p → ZMod p) (i j : ℕ) (hi : 0 < i)
    (top : i+j=p-1) (he : ∀ k < i, moment e k = 0) (hf : ∀ k < j, moment f k = 0)
    (ei : moment e i ≠ 0) (fj : moment f j ≠ 0) (h : ZMod p)
    (area : 2*h = ∑ x, e x * f x) : h + moment e i * moment f j ≠ 0 := by
  rw [complementary e f i j hi top he hf] at area
  intro hz
  have h' : moment e i * moment f j = 0 := by
    calc
      _ = 2*(h + moment e i * moment f j) - (2*h + moment e i * moment f j) := by ring
      _ = 0 := by rw [hz, area]; ring
  exact mul_ne_zero ei fj h'

end CoreCollision
#print axioms CoreCollision.kernel
#print axioms CoreCollision.convolution
#print axioms CoreCollision.complementary
#print axioms CoreCollision.no_cancellation
