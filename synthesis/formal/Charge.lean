import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace Charge
/-- Equal-area midpoint budget; b is the total cost of the even adjustments. -/
theorem budget (p n x y b S : ℚ) (hp : 0 < p)
    (h : 2*p*n = S + p^3/2)
    (hs : S = -p^2/2+p*(1+x+y+b)) :
    4*n=p^2-p+2+2*(x+y+b) := by
  apply mul_left_cancel₀ (ne_of_gt hp)
  linear_combination 2*h + 2*hs

theorem oneShift (l x y cost d : ℤ)
    (hd : y-x ≤ d) (h : cost ≥ d + 2*(l-1-y)-1) :
    2*l-3 ≤ x+y+cost := by omega

theorem farSame (l x y cost d : ℤ)
    (hd : 2*l-2-x-y ≤ d) (h : d ≤ cost+1) :
    2*l-3 ≤ x+y+cost := by omega

theorem farOpposite (l x y cost d : ℤ)
    (hd : 2*l-3-x-y ≤ d) (h : d ≤ cost) :
    2*l-3 ≤ x+y+cost := by omega

theorem twoEdges (x y a b : ℤ) (h : x=y)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    -2 ≤ (x-b)-(y-a) ∧ (x-b)-(y-a) ≤ 2 := by omega

theorem minWeight (r zeroCount cost : ℤ) (h : zeroCount ≤ 2)
    (hw : cost ≥ zeroCount + 3*(r-zeroCount)) (hr : 4 ≤ r) :
    2*r ≤ cost := by omega
#print axioms budget
#print axioms oneShift
#print axioms farSame
#print axioms farOpposite
#print axioms twoEdges
#print axioms minWeight
end Charge

namespace Charge
theorem areaGrowth (p m t n : ℚ) (hm : 2*(t+1) ≤ m)
    (hn : (p^2-p+2)*m ≤ 8*n) :
    (p^2-p+2)*(t+1) ≤ 4*n := by
  have hp : 0 ≤ p^2-p+2 := by nlinarith [sq_nonneg (p-1/2)]
  linarith [mul_le_mul_of_nonneg_left hm hp]

theorem noResonance (p i j : ℤ) (hp : 0 < p)
    (hi : 0 < i) (hj : p < 2*j) (hk : i+j ≤ p-3) :
    ¬p ∣ 4*j+i+4 ∨ ¬(2 ∣ i) ∨ 2 ∣ p := by
  by_cases e : 2 ∣ i
  · by_cases u : 2 ∣ p
    · exact .inr (.inr u)
    left
    rintro ⟨z,hz⟩
    have hl : 2 < z := by
      by_contra! h
      nlinarith
    have hr : z < 4 := by
      by_contra! h
      nlinarith
    have he : z=3 := by omega
    rw [he] at hz
    omega
  · exact .inr (.inl e)
#print axioms areaGrowth
#print axioms noResonance
end Charge
