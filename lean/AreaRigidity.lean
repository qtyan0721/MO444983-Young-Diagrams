import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
MO 444983. Elimination from the three log-coefficient rows in the adjacent case.
The log-coefficient and signed-list arguments are external.
-/
namespace AreaRigidity

variable {R : Type} [CommRing R]
def q (r : R) := r+2
def ell (r : R) := 2*r+3
def alpha (r : R) := (r+2)*(12*r^2+58*r+67)
def beta (r : R) := 33*r^4+290*r^3+1016*r^2+1869*r+1614
def gamma (r : R) := r^3+40*r^2+196*r+289
def poly (r : R) := 33*r^3+174*r^2+338*r+281

/-- Cleared log rows ell, ell+1 and ell+2. The letter s denotes the
sum of the two moments at q, x their common r-th moment. -/
structure Rows (r n x s z y b c : R) : Prop where
  lead : b = 2*ell r*x*z
  middle : 12*s*z - 24*q r*n*x*z + q r*gamma r*x*z -
    12*q r*(ell r+1)*b = 0
  last : 24*c = (ell r+2)*(48*x*y + 36*s*z + 48*n*b -
    216*q r*n*x*z - 2*alpha r*b + beta r*x*z)

/-- No division by any moment or polynomial in the parameter. -/
theorem eliminate {r n x s z y b c : R} (h : Rows r n x s z y b c) :
    24*ell r*c*z = (ell r+2)*b*(24*y + (24*r*n-r*poly r)*z) := by
  obtain ⟨hb,hs,hc⟩ := h
  subst b
  unfold alpha beta gamma q ell poly at *
  linear_combination (2*r+3)*z*hc + 3*(2*r+5)*(2*r+3)*z*hs

/-- The same calculation without clearing the common r-th moment. -/
theorem next_row {r n x s z y b c : R} (h : Rows r n x s z y b c) :
    24*c = 2*(ell r+2)*x*(24*y + (24*r*n-r*poly r)*z) := by
  obtain ⟨hb,hs,hc⟩ := h
  subst b
  unfold alpha beta gamma q ell poly at *
  linear_combination hc + 3*(2*r+5)*hs

theorem obstruction {r n m x x' s s' z y b c : R}
    (h : Rows r n x s z y b c) (h' : Rows r m x' s' z y b c) :
    (24*r*(ell r+2)*b*z)*(n-m) = 0 := by
  linear_combination eliminate h' - eliminate h

theorem unique [IsDomain R] {r n m x x' s s' z y b c : R}
    (h : Rows r n x s z y b c) (h' : Rows r m x' s' z y b c)
    (hu : 24*r*(ell r+2)*b*z ≠ 0) : n=m := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp (obstruction h h')).resolve_left hu)

/-- Twice-radius power sums give z,y,b,c in integral normalization.
This equation retains the full divisibility obstruction. -/
def integral (r n z y b c : ℤ) : Prop :=
  6*ell r*c*z = (ell r+2)*b*(6*y+(24*r*n-r*poly r)*z)

theorem integer_test {r n z y b c : ℤ} (h : integral r n z y b c) :
    24*r*(ell r+2)*b*z ∣ 6*ell r*c*z - 6*(ell r+2)*b*y +
      (ell r+2)*b*r*poly r*z := by
  refine ⟨n,?_⟩
  unfold integral at h
  linear_combination h

theorem no_removal {r n m z y b c : ℤ} (h : integral r n z y b c)
    (h' : integral r m z y b c) (hr : 0 < r) (hb : b ≠ 0) (hz : z ≠ 0) : n=m := by
  have he : 0 < ell r + 2 := by unfold ell; omega
  have hne : 24*r*(ell r+2)*b*z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hr.ne') he.ne') hb) hz
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (24*r*(ell r+2)*b*z)*(n-m) = 0 from ?_)).resolve_left hne
  unfold integral at h h'
  linear_combination h' - h

/-- The last log difference multiplied by 24 times its row index. -/
def residual (r n x s z y b c : R) :=
  24*c - (ell r+2)*(48*x*y + 36*s*z + 48*n*b -
    216*q r*n*x*z - 2*alpha r*b + beta r*x*z)

/-- Assume the first two rows persist after a common change of area.
The resulting obstruction has an exact value, even without cancellation. -/
theorem residual_change {r n m x s s' z y b c : R}
    (h : Rows r n x s z y b c)
    (hm : 12*s'*z - 24*q r*m*x*z + q r*gamma r*x*z -
      12*q r*(ell r+1)*b = 0) :
    residual r m x s' z y b c = -48*(ell r+2)*r*x*z*(m-n) := by
  obtain ⟨hb, hs, hc⟩ := h
  subst b
  unfold residual alpha beta gamma q ell at *
  linear_combination hc + 3*(2*r+5)*hs - 3*(2*r+5)*hm

theorem residual_ne [IsDomain R] {r n m x s s' z y b c : R}
    (h : Rows r n x s z y b c)
    (hm : 12*s'*z - 24*q r*m*x*z + q r*gamma r*x*z -
      12*q r*(ell r+1)*b = 0)
    (hu : -48*(ell r+2)*r*x*z ≠ 0) (hne : m ≠ n) :
    residual r m x s' z y b c ≠ 0 := by
  rw [residual_change h hm]
  exact mul_ne_zero hu (sub_ne_zero.mpr hne)

/-- At minimum difference mass the rational function gives two low-order
identities in terms of the common quadratic denominator coefficient d. -/
theorem min_mass {r n x s z y b c d : R}
    (h : Rows r n x s z y b c)
    (hy : q r*y = -(q r+2)*d*z)
    (hc : ell r*c = -2*(ell r+2)*d*b) :
    (r*(ell r+2)*b*z)*(24*d + q r*(24*n-poly r)) = 0 := by
  have he := eliminate h
  unfold q at *
  linear_combination -(r+2)*he + 24*(r+2)*z*hc - 24*(ell r+2)*b*hy

/-- A is the sum of the squared doubled radii on one difference list.
If 3 divides r, the resulting integer equation cannot hold. -/
theorem min_mass_mod_three (r n A : ℤ) (hr : 3 ∣ r)
    (h : 3*A = q r*(24*n-poly r)) : False := by
  obtain ⟨t, rfl⟩ := hr
  have hd : (3:ℤ) ∣ 562 := by
    use -A + 16*n + 24*t*n - 281*t -
      (3*t+2)*(297*t^3 + 522*t^2 + 338*t)
    unfold poly q at h
    linear_combination h
  norm_num at hd

theorem main_constant : (2:ℤ)*poly 2 = 6*639 := by norm_num [poly]

end AreaRigidity
