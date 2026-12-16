import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Band

/-- Eliminate the content moment from the mixed seventh and ninth rows. -/
theorem mass (q n X Z d₇ d₉ E T : ℝ)
    (h7 : d₇ = 14*X*Z) (hne : d₇ ≠ 0)
    (h9 : d₉ = d₇*(45*q^2 + 18/5*E))
    (hr : n = d₉/(36*X*Z) - (35/2*q^2 + 5*T)/2 + 639/8) :
    n = 35/4*q^2 + 7/5*E - 5/2*T + 639/8 := by
  have hx : X*Z ≠ 0 := fun h => hne (by rw [h7, mul_assoc, h, mul_zero])
  have h : d₉/(36*X*Z) = (14/36)*(45*q^2+18/5*E) := by
    rw [div_eq_iff (by rw [mul_assoc]; exact mul_ne_zero (by norm_num) hx)]
    rw [h9,h7]
    ring
  rw [hr,h]
  ring

theorem area_gap (q n E T : ℝ)
    (hn : n ≤ q^2) (he : 0 ≤ E)
    (ht : T ≤ 3*q^2) (h : n = 35/4*q^2 + 7/5*E - 5/2*T + 639/8) :
    False := by linarith [sq_nonneg q]

/-- The quotient of the fifth and third signed sums is nonnegative for a
zero sum of three or four entries. Take c=0 for three entries. -/
theorem four (a b c d : ℝ) (h : a+b+c+d=0) :
    6*(a^5+b^5+c^5+d^5) =
      5*(a^2+b^2+c^2+d^2)*(a^3+b^3+c^3+d^3) ∧
    a^3+b^3+c^3+d^3 = -3*(a+b)*(b+c)*(c+a) := by
  have e : d = -(a+b+c) := by linarith
  rw [e]
  constructor <;> ring

theorem two_flip (a b L : ℝ) (ha : a^2 ≤ L^2) (hb : b^2 ≤ L^2) :
    a^3+b^3=(a+b)*(a^2-a*b+b^2) ∧
    0 ≤ a^2-a*b+b^2 ∧ a^2-a*b+b^2 ≤ 3*L^2 := by
  refine ⟨by ring, ?_, ?_⟩
  · nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  · nlinarith [sq_nonneg (a+b)]

/-- Uniform bounds for the all-changing case. -/
theorem all_change (q L T : ℝ) (hl : 3 ≤ L) (hq : 26*L ≤ q)
    (ht : T ≤ 3/4*q^2+3*L^2+8/5*(3*L*(L+1)+15*q*(2*L+1))) :
    T ≤ 3*q^2 := by
  nlinarith only [ht,mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 45*q+210*L+500 by linarith),
    mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ L by linarith),hl,sq_nonneg (q-26*L),
    mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ L by linarith)]

/-- If the third signed sum is nonzero, a small core cannot pay the cost
forced by row 10. V is the sum of squares of runner areas. -/
theorem small_core (Q T n W B Y R : ℝ)
    (hQ : 79^2 ≤ Q) (hn : n ≤ Q) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (h1 : 3/2*n^2 ≤ 11/50*W)
    (h2 : Y ≥ W/4 + 50*B + T)
    (h3 : R ≥ 75/4*Q-6/26*B)
    (hT : 0 ≤ T)
    (hy : Y = 3/2*n^2 + 531/4*n + 15741/2 - 30*R) :
    False := by linarith

#print axioms mass
#print axioms area_gap
#print axioms four
#print axioms two_flip
#print axioms all_change
#print axioms small_core
end Band
