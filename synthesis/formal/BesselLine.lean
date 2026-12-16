import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Basic

namespace T06.Pairs
variable {K : Type*} [Field K]

/-- For a polynomial eigenrow of the Bessel connection, the constant
    coefficient of its multiplier is 0 or -1. -/
theorem origin (A B c : K) (live : A ≠ 0 ∨ B ≠ 0)
    (e : c*A = 0) (f : (c+1)*B = 0) : c = 0 ∨ c = -1 := by
  rcases live with h|h
  · exact Or.inl ((mul_eq_zero.mp e).resolve_right h)
  · right
    have u := (mul_eq_zero.mp f).resolve_right h
    linear_combination u

/-- Compare two highest coefficients. u,v are the coefficients in
    degree n-1, taken to be zero when n = 0. -/
theorem infinity (n A B u v c d : K) (two : (2:K) ≠ 0)
    (live : A ≠ 0 ∨ B ≠ 0)
    (ha : 2*B = d*A) (hb : 2*A = d*B)
    (ga : n*A+2*v = c*A+d*u) (gb : (n-1)*B+2*u = c*B+d*v) :
    2*n-1 = 2*c := by
  have hA : A ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at ha
    exact (live.resolve_left (not_not.mpr bad)) ((mul_eq_zero.mp ha).resolve_left two)
  have square : A^2 = B^2 := by
    apply mul_left_cancel₀ two
    linear_combination A * hb - B * ha
  have key : (2*n - 1 - 2*c)*A^2 = 0 := by
    linear_combination A * ga + B * gb - u*ha - v*hb + (n-1-c)*square
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (pow_ne_zero _ hA))

/-- No bounded polynomial line: the input equations are the bottom and
    top two coefficient comparisons, after primitive normalization. -/
theorem noLine (n A B u v c d a b : K) (two : (2:K) ≠ 0)
    (hm : 2*n-1 ≠ 0) (hp : 2*n+1 ≠ 0)
    (low : a ≠ 0 ∨ b ≠ 0) (e : c*a = 0) (f : (c+1)*b = 0)
    (live : A ≠ 0 ∨ B ≠ 0)
    (ha : 2*B = d*A) (hb : 2*A = d*B)
    (ga : n*A+2*v = c*A+d*u) (gb : (n-1)*B+2*u = c*B+d*v) : False := by
  have t := infinity n A B u v c d two live ha hb ga gb
  rcases origin a b c low e f with z|z
  · apply hm
    linear_combination t + 2*z
  · apply hp
    linear_combination t + 2*z

theorem cutoff (M L A C : ℕ) (bound : 25*L+7*A+6*C+4 ≤ M)
    (d : ℕ) (hd : d+2 = 4*L+A+C) :
    6*d+15 < M-A-L ∧ 2*(6*d+15)+1 < 2*M+1 := by omega

theorem odd_cutoff (M L A C : ℕ) (bound : 13*L+4*A+3*C ≤ M)
    (d : ℕ) (hd : d+2 = 4*L+A+C) :
    3*d+3 < M-A-L ∧ 2*(3*d+3)+1 < 2*M+1 := by omega

#print axioms origin
#print axioms infinity
#print axioms noLine
#print axioms cutoff
#print axioms odd_cutoff
end T06.Pairs
