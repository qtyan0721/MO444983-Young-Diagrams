import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MO444983.Dyadic
open Finset

/-- If F = y + 2y(DF+F) + y F^2 then all even coefficients are
    divisible by 4. Here the odd convolution coefficient is written
    using twice the sum over its lower half. -/
theorem even_four (F : ℕ → ℤ) (h0 : F 0 = 0)
    (step : ∀ m : ℕ, F (2*(m+1)) = 4*(m+1 : ℤ)*F (2*m+1) +
       2 * (∑ i ∈ range (m+1), F i * F (2*m+1-i))) :
    ∀ m, 4 ∣ F (2*m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [h0]
    | succ m =>
      rw [step,Finset.mul_sum]
      apply dvd_add
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · apply Finset.dvd_sum
        intro i hi
        have hl := mem_range.mp hi
        by_cases h : i % 2 = 0
        · have hp : 4 ∣ F i := by
            simpa [show 2*(i/2)=i by omega] using ih (i/2) (by omega)
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp _) _
        · have hp : 4 ∣ F (2*m+1-i) := by
            simpa [show 2*((2*m+1-i)/2)=2*m+1-i by omega] using
              ih ((2*m+1-i)/2) (by omega)
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp _) _

/-- Euler factors of U. If the first exponent is one, the ghost
    coefficient at a power of two is odd. -/
theorem ghost (c : ℕ → ℤ) (hc : c 0 = 1) (k : ℕ) :
    ∃ w : ℤ, -(∑ j ∈ range (k+1), (2:ℤ)^j*c j) = 2*w+1 := by
  induction k with
  | zero => exact ⟨-1,by simp [hc]⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w - 2^k*c (k+1),?_⟩
    rw [sum_range_succ,pow_succ]
    linarith

/-- Cancelling an odd integer from divisibility by arbitrary powers of two. -/
theorem odd_cancel (a b : ℤ) (k : ℕ)
    (h : (2:ℤ)^k ∣ a*(2*b+1)) : (2:ℤ)^k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨w,hw⟩ := h
    have he : a = 2*(2^k*w-a*b) := by linarith
    set v := 2^k*w-a*b
    have hd : (2:ℤ)^k ∣ v*(2*b+1) := by
      refine ⟨w,?_⟩
      rw [he] at hw
      linarith
    rw [he,pow_succ,mul_comm ((2:ℤ)^k)]
    exact mul_dvd_mul_left _ (ih v hd)

theorem count (a b k : ℕ) (w : ℤ) (ha : a < 2^(k+1)) (hb : b < 2^(k+1))
    (hd : (2:ℤ)^(k+1) ∣ ((a:ℤ)-b)*(2*w+1)) : a=b := by
  have hh := odd_cancel _ _ _ hd
  have h1 : (a:ℤ) < 2^(k+1) := by exact_mod_cast ha
  have h2 : (b:ℤ) < 2^(k+1) := by exact_mod_cast hb
  obtain ⟨v,hv⟩ := hh
  rcases lt_trichotomy v 0 with h|h|h
  · have hp := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega)
      (show (0:ℤ) ≤ 2^(k+1) by omega)
    linarith
  · rw [h,mul_zero] at hv
    omega
  · have hp := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega)
      (show (0:ℤ) ≤ 2^(k+1) by omega)
    linarith

#print axioms even_four
#print axioms ghost
#print axioms odd_cancel
#print axioms count
end MO444983.Dyadic
