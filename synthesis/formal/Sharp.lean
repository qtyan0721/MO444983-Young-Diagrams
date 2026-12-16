import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Sharp

/-- Odd-prime family. The two hypotheses are the congruences from the
    binomial expansion and the paired power sum respectively. -/
theorem residue (t u v w s n p d : ℤ) (hp : p = 2*t+1) (hn : n = p^2*u)
    (h : d = -(3*p-1)*n*s + n^2*w)
    (hs : 2*s = -(3*p-2)*p + p^2*v) :
    d = n*p + n*p^2*(9*t-(3*t+1)*v+u*w) := by
  rw [h,hn,hp]
  rw [hp] at hs
  linear_combination -(3*t+1)*(2*t+1)^2*u*hs

theorem exact_loss (n p d z : ℤ) (hn : 0 < n) (hp : 1 < p)
    (hd : d=n*p+n*p^2*z) : n*p ∣ d ∧ ¬n*p^2 ∣ d := by
  have hpos : 0 < n*p := mul_pos hn (by linarith)
  refine ⟨⟨1+p*z, by rw [hd]; ring⟩, ?_⟩
  rintro ⟨y,hy⟩
  have e : n*p*(p*(y-z))=n*p*1 := by linear_combination hd - hy
  have e' := mul_left_cancel₀ (ne_of_gt hpos) e
  by_cases h : y-z ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p by linarith) h]
  · have ht : 1 ≤ y-z := by omega
    nlinarith
#print axioms residue
#print axioms exact_loss
end Sharp
