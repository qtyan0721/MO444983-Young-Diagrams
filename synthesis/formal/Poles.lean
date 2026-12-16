import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace T07.Poles
open Finset
variable {ι : Type} {K : Type} [Field K]
theorem moments (x : ι → K) (s : Finset ι) (w : ι → K)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ≠ x j)
    (mom : ∀ k < s.card, ∑ i ∈ s, w i * (x i)^k = 0) : ∀ i ∈ s, w i = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at mom
    have aux : ∀ k < s.card, ∑ i ∈ s, w i * (x i - x a) * x i ^ k = 0 := by
      intro k hk
      have u := mom k (by omega)
      have v := mom (k+1) (by omega)
      rw [sum_insert ha] at u v
      calc
        _ = (w a * x a ^ (k+1) + ∑ i ∈ s, w i * x i ^ (k+1)) -
            (w a * x a ^ k + ∑ i ∈ s, w i * x i ^ k)*x a := by
          rw [add_mul, add_sub_add_comm, pow_succ, sum_mul, ← sum_sub_distrib]
          have z : w a * (x a ^ k * x a) - w a * x a ^ k * x a = 0 := by ring
          rw [z, zero_add]
          apply sum_congr rfl
          intro i _
          rw [pow_succ]
          ring
        _ = 0 := by rw [u, v, zero_mul, sub_zero]
    have sub := ih (fun i => w i * (x i - x a))
      (fun i hi j hj => sep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) aux
    have zero (i) (hi : i ∈ s) : w i = 0 :=
      (mul_eq_zero.mp (sub i hi)).resolve_right (sub_ne_zero.mpr
        (sep i (mem_insert_of_mem hi) a (mem_insert_self _ _) (by rintro rfl; contradiction)))
    intro i hi
    rcases mem_insert.mp hi with h|h
    · subst i
      have u := mom 0 (by omega)
      rw [sum_insert ha, sum_eq_zero (fun b hb => by rw [zero b hb, zero_mul])] at u
      simpa using u
    · exact zero i h

/-- Inverse coefficient of a sum of poles of the same order k at degree k+j.
We leave the common binomial factor explicit. -/
def coeff (s : Finset ι) (x w : ι → K) (c : ℕ → K) (j : ℕ) : K :=
  c j * ∑ i ∈ s, w i * x i ^ j

theorem first_nonzero (s : Finset ι) (x w : ι → K) (c : ℕ → K)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ≠ x j)
    (unit : ∀ j < s.card, c j ≠ 0)
    (live : ∃ i ∈ s, w i ≠ 0) :
    ∃ j < s.card, coeff s x w c j ≠ 0 := by
  by_contra! bad
  have h : ∀ j < s.card, ∑ i ∈ s, w i * x i ^ j = 0 := by
    intro j hj
    exact (mul_eq_zero.mp (bad j hj)).resolve_left (unit j hj)
  obtain ⟨i,hi,nz⟩ := live
  exact nz (moments x s w sep h i hi)

theorem binomial_units (k n : ℕ) (c : ℕ → K) (pc : c 0 ≠ 0)
    (rise : ∀ j < n, (j+1:ℕ) * c (j+1) = ((k+j:ℕ) : K) * c j)
    (hu : ∀ j < n, ((k+j:ℕ) : K) ≠ 0) : ∀ i ≤ n, c i ≠ 0 := by
  intro i hi
  induction i with
  | zero => exact pc
  | succ j ih =>
    intro no
    have z := rise j hi
    rw [no,mul_zero] at z
    exact mul_ne_zero (hu j hi) (ih (by omega)) z.symm

theorem height (e a b v w : ℕ) (hv : v < e) (hw : w < e)
    (eq : e*a+v=e*b+w) : a=b ∧ v=w := by
  have h : a=b := by
    rcases lt_trichotomy a b with h|h|h
    · have z := Nat.mul_le_mul_left e (show a+1 ≤ b from h)
      rw [Nat.mul_add,Nat.mul_one] at z
      omega
    · exact h
    · have z := Nat.mul_le_mul_left e (show b+1 ≤ a from h)
      rw [Nat.mul_add,Nat.mul_one] at z
      omega
  exact ⟨h, by rw [h] at eq; omega⟩

/-- The valuation of the folded product identifies its pole order.
The leading inverse degree then violates the sparse support bound. -/
theorem asymmetric (e D r t k f v w : ℕ) (hv : v < e) (hw : w < e)
    (hval : e*f+w=e+(e*k+v)) (hr : 2*D ≤ r) (ht : k ≤ t)
    (active : r+t+1 < f+2*D) : False := by
  have a : f = k+1 := (height e f (k+1) w v hw hv (by rw [hval]; ring)).1
  omega

theorem order_count (a b i j h : ℕ) (mixed : (a+i)+(b+j)+1 < a+b+h) :
    i+j+2 ≤ h := by omega

theorem equal_depth (a i j h : ℕ) (lt : i < j)
    (pi : 2 ∣ (a+i)) (pj : 2 ∣ (a+j))
    (mixed : (a+i)+(a+j)+1 < a+a+h) :
    2*i+4 ≤ h := by omega

theorem square_test (r u : K) (hr : r ≠ 0) (hu : u ≠ 0) (sq : r*u^2=0) :
    False := mul_ne_zero hr (pow_ne_zero 2 hu) sq

#print axioms moments
#print axioms first_nonzero
#print axioms binomial_units
#print axioms height
#print axioms asymmetric
#print axioms order_count
#print axioms equal_depth
#print axioms square_test
end T07.Poles
