import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace SupportGap

-- Four summed weights. Work over Q so no truncated division is involved.
def merge (r q : ℚ) := (r+q+1)*(r+q)/2
def splitWeight (r q : ℚ) := r*q*(r*q + r*(r+q+2))/4
def triple (r q : ℚ) := q*(q+1)*r*(q-r)/2
def twoPairs (r q : ℚ) := r*q*r*(r-2)/4

theorem eliminate (r q D T : ℚ) (first : T - r*q*D = 0) :
    -merge r q*T + (triple r q + twoPairs r q - splitWeight r q)*D =
    -(r^2*q*(4*q+r+4)*D)/2 := by
  rw [sub_eq_zero.mp first]
  unfold merge triple twoPairs splitWeight
  ring

theorem obstruction (r q c u v T : ℚ)
    (hr : 0 < r) (hq : 0 < q) (hc : c ≠ 0) (hd : v ≠ u)
    (first : T - r*q*(c*(v-u)) = 0)
    (second : -merge r q*T + (triple r q + twoPairs r q - splitWeight r q)*(c*(v-u)) +
       (if q = r+2 then q*(v^2-u^2)/2 else 0) = 0) :
    q=r+2 ∧ v+u=r^2*(5*r+12)*c := by
  rw [eliminate _ _ _ _ first] at second
  have hn : q*(v-u) ≠ 0 := mul_ne_zero hq.ne' (sub_ne_zero.mpr hd)
  split at second
  next e =>
    refine ⟨e, ?_⟩
    apply mul_left_cancel₀ hn
    subst q
    linarith only [second]
  next =>
    have hp : r^2*q*(4*q+r+4) ≠ 0 := by positivity
    have h := mul_ne_zero hp (mul_ne_zero hc (sub_ne_zero.mpr hd))
    exact False.elim (h (by linarith only [second]))

-- If the first visible difference is a square, its two inputs
-- have already been oriented by transpose.
theorem visibleSquare (r u v : ℚ) (hr : 0 < r) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hne : u ≠ v) : r*(v^2-u^2)/2 ≠ 0 := by
  have hp : 0 < v+u := by rcases lt_or_gt_of_ne hne with h|h <;> linarith
  rw [sq_sub_sq]
  exact div_ne_zero (mul_ne_zero hr.ne' (mul_ne_zero hp.ne'
    (sub_ne_zero.mpr (Ne.symm hne)))) (by norm_num)
#print axioms eliminate
#print axioms obstruction
#print axioms visibleSquare
end SupportGap
