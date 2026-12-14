import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Reduction of the infinite staircase parameter to finite tests

All variables are integers. The input consists of the signed differences
of the two ordered quotient component sizes and content sums, and the
unsigned moment differences. The Young diagram to moment translation
and the terminal interpolation are separate from these algebraic lemmas.
-/
namespace MovingMoments

/-- In the signed first-moment test the size difference v is even.
An odd parameter then forces either exact agreement of both coefficients,
or an explicit cutoff. -/
theorem size_cutoff {v d t m : ℤ} (positive : 0 < t) (odd : ∃ z, t = 2*z+1)
    (bound : -m ≤ d ∧ d ≤ m) (eq : v*t + 4*d = 0) :
    t ≤ m ∨ (v = 0 ∧ d = 0) := by
  obtain ⟨z,hz⟩ := odd
  have h : v = 4 * (-d * (1-2*z) + v*z*z) := by
    rw [hz] at eq
    linear_combination (1-2*z) * eq
  by_cases h0 : v = 0
  · right
    rw [h0,zero_mul] at eq
    exact ⟨h0,by omega⟩
  left
  generalize -d * (1-2*z) + v*z*z = k at h
  rcases show v ≤ -4 ∨ 4 ≤ v by omega with hv|hv
  · nlinarith [mul_le_mul_of_nonneg_right hv positive.le]
  · nlinarith [mul_le_mul_of_nonneg_right hv positive.le]

/-- After equality of the affine first moment as polynomials,
the second and fourth tests either pick a single candidate or agree identically.
In the last case the seventh terminal test is at most quadratic.
Here x = a*t + 4*b is the common first moment. -/
theorem tail_cases {t u₁ u₂ u₃ u₄ u₅ u₆ v₂ v₃ a b : ℤ}
    (h2 : t*u₁ + 2*u₂ = 0)
    (h4 : t^3*u₁ + 6*t^2*u₂ + 16*t*u₃ + 16*u₄ = 0)
    (h7 : 24*u₁*t^5 + 240*u₂*t^4 + 1280*u₃*t^3 + 3840*u₄*t^2 +
       6144*u₅*t + 4096*u₆ - 128*(a*t+4*b)*(48*t*v₂+64*v₃) = 0) :
    (u₁ ≠ 0 ∧ t*u₁ = -2*u₂) ∨
    (u₁ = 0 ∧ u₂ = 0 ∧ u₃ ≠ 0 ∧ t*u₃ = -u₄) ∨
    (u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 ∧ u₄ = 0 ∧
     (-3*a*v₂)*t^2 + (3*u₅-4*a*v₃-12*b*v₂)*t + (2*u₆-16*b*v₃) = 0) := by
  by_cases h : u₁ = 0
  · subst u₁
    have h' : u₂ = 0 := by linarith
    subst u₂
    right
    by_cases k : u₃ = 0
    · subst u₃
      have k' : u₄ = 0 := by linarith
      subst u₄
      right
      refine ⟨rfl,rfl,rfl,rfl,?_⟩
      apply mul_left_cancel₀ (show (2048 : ℤ) ≠ 0 by norm_num)
      linear_combination h7
    · exact Or.inl ⟨rfl,rfl,k,by linarith⟩
  · exact Or.inl ⟨h,by linarith⟩

/-- Pairwise test with no area bound. -/
theorem tail_unique {t s u v : ℤ} (hu : u ≠ 0) (ht : t*u=v) (hs : s*u=v) :
    t=s := mul_right_cancel₀ hu (ht.trans hs.symm)

/-- A quadratic with three distinct integer roots vanishes identically. -/
theorem three_roots {t s u a b c : ℤ} (h1 : t ≠ s) (h2 : t ≠ u) (h3 : s ≠ u)
    (ht : a*t^2+b*t+c=0) (hs : a*s^2+b*s+c=0) (hu : a*u^2+b*u+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have d : a*(t+s)+b=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h1)
    linear_combination ht - hs
  have e : a*(t+u)+b=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h2)
    linear_combination ht - hu
  have ha : a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h3)
    linear_combination d - e
  subst a
  simp at d
  subst b
  exact ⟨rfl,rfl,by simpa using ht⟩
end MovingMoments
