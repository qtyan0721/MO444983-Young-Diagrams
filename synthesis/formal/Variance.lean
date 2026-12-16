import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace T07.Variance
open Finset
variable {ι : Type} (s : Finset ι) (x y : ι → ℤ)

/-- Ordered-pair version of the variance identity. -/
theorem pairSum :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2) =
    2*((s.card : ℤ)*(∑ i ∈ s, x i^2) - (∑ i ∈ s, x i)^2) := by
  have aux (i : ι) :
      (∑ j ∈ s, (x i - x j)^2) =
      (s.card:ℤ)*x i^2 - 2*x i*(∑ j ∈ s, x j) + ∑ j ∈ s, x j^2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  simp_rw [aux, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    nsmul_eq_mul]
  ring

theorem gapBound
    (h : ∀ i ∈ s, ∀ j ∈ s, (x i-x j)^2 ≤ (y i-y j)^2) :
    (s.card:ℤ)*(∑ i ∈ s, x i^2)-(∑ i ∈ s, x i)^2 ≤
    (s.card:ℤ)*(∑ i ∈ s, y i^2)-(∑ i ∈ s, y i)^2 := by
  have a := sum_le_sum (s:=s) (fun i hi => sum_le_sum (s:=s) (h i hi))
  rw [pairSum,pairSum] at a
  omega

theorem gapEquality
    (h : ∀ i ∈ s, ∀ j ∈ s, (x i-x j)^2 ≤ (y i-y j)^2)
    (he : (s.card:ℤ)*(∑ i ∈ s, x i^2)-(∑ i ∈ s, x i)^2 =
      (s.card:ℤ)*(∑ i ∈ s, y i^2)-(∑ i ∈ s, y i)^2) :
    ∀ i ∈ s, ∀ j ∈ s, (x i-x j)^2 = (y i-y j)^2 := by
  have a := (sum_eq_sum_iff_of_le (s:=s)
    (fun i hi => sum_le_sum (s:=s) (h i hi))).mp
  intro i hi
  apply (sum_eq_sum_iff_of_le (h i hi)).mp
  apply a _ i hi
  rw [pairSum, pairSum, he]

/-- K is the common folded content sum. Reflect both pairs so a row gives +N. -/
theorem endpoints (N K a b : ℤ) (ha : a ≤ N) (hb : b ≤ N) (h : a+b=K) :
    a^2+b^2 ≤ N^2+(K-N)^2 ∧
    (a^2+b^2=N^2+(K-N)^2 → (a=N ∧ b=K-N) ∨ (b=N ∧ a=K-N)) := by
  have e : N^2+(K-N)^2-(a^2+b^2) = 2*((N-a)*(N-b)) := by rw [← h]; ring
  constructor
  · have u := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    omega
  · intro hx
    have z : (N-a)*(N-b) = 0 := by omega
    rcases mul_eq_zero.mp z with g|g <;> omega

theorem combine (n u v k l w kmax cap : ℤ)
    (hn : 0<n) (hu : n*u-k^2 ≤ cap) (hv : n*v-l^2 ≤ cap)
    (hk : k^2+l^2 ≤ kmax) (hw : n*w=2*cap+kmax) :
    u+v ≤ w ∧ (u+v=w → n*u-k^2=cap ∧ n*v-l^2=cap ∧ k^2+l^2=kmax) := by
  have base : n*(u+v) ≤ n*w := by rw [mul_add]; omega
  refine ⟨le_of_mul_le_mul_left base hn, ?_⟩
  intro he
  rw [← he,mul_add] at hw
  omega

theorem restricted (p n a b k : ℤ) (_hp : 0 < p)
    (hn : 2*n*(n-1)<p^2)
    (ha : - (n*(n-1)) ≤ a ∧ a ≤ n*(n-1))
    (hb : - (n*(n-1)) ≤ b ∧ b ≤ n*(n-1))
    (hk : a-b=p^2*k) : a=b := by
  have h : 0 < p^2 := by nlinarith
  rcases lt_trichotomy k 0 with lt|eq|gt
  · have r := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) h.le
    nlinarith
  · rw [eq,mul_zero] at hk
    omega
  · have r := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) h.le
    nlinarith

#print axioms pairSum
#print axioms gapBound
#print axioms gapEquality
#print axioms endpoints
#print axioms combine
#print axioms restricted
end T07.Variance
