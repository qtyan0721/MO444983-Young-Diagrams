import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MO444983.Gaps
noncomputable section

def lin (x : ℝ) := (1-4*x)/48
def quad (x : ℝ) := (4*x-1)*(4*x-9)/2560
def pair (x y : ℝ) := quad x + quad y + lin x * lin y

/-- A change of core area by one cannot mimic two tight pairs. -/
theorem parity (h k : ℤ) : 50 ≠ 4*(h^2+k^2) := by omega

theorem obstruction (h k : ℤ) (a b : ℝ) (hd : a = b+1) :
    a + lin ((h:ℝ)^2) + lin ((k:ℝ)^2) ≠ b := by
  intro he
  unfold lin at he
  have hz : (50:ℝ) = 4*((h:ℝ)^2+(k:ℝ)^2) := by linarith
  exact parity h k (by exact_mod_cast hz)

theorem identify (x y z w : ℝ)
    (h1 : lin x + lin y = lin z + lin w)
    (h2 : pair x y = pair z w) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  unfold lin at h1
  have hs : x+y=z+w := by linarith
  unfold pair quad lin at h2
  have hp : x*y=z*w := by
    linarith only [h2,hs,congrArg (fun t : ℝ => t^2) hs]
  have hz : (x-z)*(x-w)=0 := by
    linarith only [hp,congrArg (fun t : ℝ => x*t) hs]
  rcases mul_eq_zero.mp hz with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- Once the matched series has constant term one, coefficient
    cancellation is triangular over any fixed range. -/
theorem cancel (a b c : ℕ → ℝ) (N : ℕ) (hc : c 0 = 1)
    (he : ∀ n ≤ N, (∑ j ∈ Finset.range (n+1), a j * c (n-j)) =
                  (∑ j ∈ Finset.range (n+1), b j * c (n-j))) :
    ∀ n ≤ N, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hz := he n hn
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.sub_self,hc,mul_one,mul_one] at hz
    have low : (∑ j ∈ Finset.range n, a j * c (n-j)) =
               (∑ j ∈ Finset.range n, b j * c (n-j)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).le.trans hn)]
    exact add_left_cancel (low ▸ hz : (∑ j ∈ Finset.range n, b j * c (n-j)) + a n =
      (∑ j ∈ Finset.range n, b j * c (n-j)) + b n)

#print axioms parity
#print axioms obstruction
#print axioms identify
#print axioms cancel
end
end MO444983.Gaps
