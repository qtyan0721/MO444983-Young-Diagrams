import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace T07.Cubic
open Finset
variable {ι : Type}
-- Clearing denominators, with x=2*beta+1 and z=s/p, multiply
-- (u-a)(u-b)(u-c) by 8*p^3 at u=x/2.
def box (p s w x : ℤ) := (p*(x+2*w+1))*(p*(x+1))*(p*(x-2*w-2)+6*s)
def sq (p s w x : ℤ) := (p*x+2*s)*(p*(x-2*w)+2*s)*(p*(x+2*w)+2*s)

theorem step_box (p s w d : ℤ) :
    box p s w (2*d+1) - box p s w (2*d-1)
    = 24*p*(p*d+s)^2 + box p s w 1 - box p s w (-1) -24*p*s^2 := by
  unfold box
  ring

theorem step_sq (p s w d : ℤ) :
    sq p s w (2*d+1) - sq p s w (2*d-1)
    = 24*p*(p*d+s)^2 + sq p s w 1 - sq p s w (-1) -24*p*s^2 := by
  unfold sq
  ring

theorem box_sign (p s w i : ℤ) (hp : 0<p) (h1 : p < 6*s)
    (h2 : 2*s < p) (hw : 1 ≤ w) :
    let v := box p s w (2*i+1)
    (v<0 ↔ i < -w-1 ∨ (0 ≤ i ∧ i<w)) ∧
    (v=0 ↔ i = -w-1 ∨ i = -1) := by
  dsimp [box]
  have low (h : i < w) : p*(2*i+1-2*w-2)+6*s < 0 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 2*i+1-2*w-2 ≤ -3 by omega) hp.le]
  have high (h : w ≤ i) : 0 < p*(2*i+1-2*w-2)+6*s := by
    nlinarith [mul_le_mul_of_nonneg_left (show -1 ≤ 2*i+1-2*w-2 by omega) hp.le]
  rcases lt_trichotomy i (-w-1) with a|a|a
  · have h := mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hp (show 2*i+1+2*w+1<0 by omega))
       (mul_neg_of_pos_of_neg hp (show 2*i+1+1<0 by omega))) (low (by omega))
    omega
  · rw [show 2*i+1+2*w+1=0 by omega,mul_zero,zero_mul,zero_mul]
    omega
  have ha := mul_pos hp (show 0 < 2*i+1+2*w+1 by omega)
  rcases lt_trichotomy i (-1) with b|b|b
  · have h := mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg hp (show 2*i+1+1 < 0 by omega)))
      (low (by omega))
    omega
  · rw [show 2*i+1+1=0 by omega,mul_zero,mul_zero,zero_mul]
    omega
  have hb := mul_pos ha (mul_pos hp (show 0 < 2*i+1+1 by omega))
  by_cases hc : i<w
  · have h := mul_neg_of_pos_of_neg hb (low hc)
    omega
  · have h := mul_pos hb (high (by omega))
    omega

theorem sq_sign (p s w i : ℤ) (hp : 0<p) (h1 : 0 ≤ s)
    (h2 : 2*s < p) (hw : 0 ≤ w) :
    let v := sq p s w (2*i+1)
    (v<0 ↔ i < -w ∨ (0 ≤ i ∧ i<w)) ∧ v ≠ 0 := by
  dsimp [sq]
  have l (u : ℤ) (h : u ≤ -1) : p*u+2*s < 0 := by nlinarith
  have r (u : ℤ) (h : 1 ≤ u) : 0 < p*u+2*s := by nlinarith
  by_cases a : i < -w
  · have h := mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (l (2*i+1) (by omega)) (l (2*i+1-2*w) (by omega)))
      (l (2*i+1+2*w) (by omega))
    omega
  have hc := r (2*i+1+2*w) (by omega)
  by_cases b : i < 0
  · have h := mul_pos
      (mul_pos_of_neg_of_neg (l (2*i+1) (by omega)) (l (2*i+1-2*w) (by omega))) hc
    omega
  have ha := r (2*i+1) (by omega)
  by_cases d : i < w
  · have h := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (l (2*i+1-2*w) (by omega))) hc
    omega
  · have h := mul_pos (mul_pos ha (r (2*i+1-2*w) (by omega))) hc
    omega

theorem optimum (s : Finset ι) (v a b : ι → ℤ)
    (amin : ∀ i ∈ s, (v i < 0 → a i = 1) ∧ (0 < v i → a i = 0))
    (range : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    (∑ i ∈ s, v i*a i) ≤ ∑ i ∈ s, v i*b i ∧
    ((∑ i ∈ s, v i*a i) = ∑ i ∈ s, v i*b i →
       ∀ i ∈ s, v i ≠ 0 → a i = b i) := by
  have le : ∀ i ∈ s, v i*a i ≤ v i*b i := by
    intro i hi
    rcases lt_trichotomy (v i) 0 with h|h|h
    · rw [(amin i hi).1 h]; exact mul_le_mul_of_nonpos_left (range i hi).2 h.le
    · simp [h]
    · rw [(amin i hi).2 h]; exact mul_le_mul_of_nonneg_left (range i hi).1 h.le
  refine ⟨sum_le_sum le, ?_⟩
  intro e i hi hv
  exact mul_left_cancel₀ hv ((sum_eq_sum_iff_of_le le).mp e i hi)

theorem two_slots (w count total : ℤ) (hw : 0 < w)
    (a : total = 2*w^2+w*count) (b : total=2*w^2+w) : count=1 := by
  apply mul_left_cancel₀ (show w≠0 by omega)
  linear_combination b-a

#print axioms step_box
#print axioms step_sq
#print axioms box_sign
#print axioms sq_sign
#print axioms optimum
#print axioms two_slots
end T07.Cubic
