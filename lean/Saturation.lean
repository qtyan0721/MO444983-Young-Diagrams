import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace EndpointObstruction

/-- Area estimate after deletion of common endpoints. With offset one this is
    the general estimate. With offset zero it applies after strictness. -/
theorem area (q s L e N a : ℚ) (hq : 0 ≤ 3*q-a)
    (counts : L+e=2*(q+s)) (bound : e ≤ 3*s+a)
    (mass : L^2+e^2 ≤ 4*N) : (3*q-a)^2 ≤ 10*N := by
  have h : 2*(3*q-a) ≤ 3*L+e := by linarith
  have hs : (2*(3*q-a))^2 ≤ (3*L+e)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3*L+e+2*(3*q-a) by linarith)]
  nlinarith [sq_nonneg (L-3*e)]

/-- At a cross-pair, t^q = w and t^(2q-1) = h.
    Eliminating the two values of V gives the root equation. -/
theorem crossRoot (w h t u v um vm d dm j : ℚ)
    (hh : h ≠ 0) (power : w*w=h*t)
    (hv : u-v=w*d) (hm : um-vm=w*dm)
    (cross : u=0) (cross' : vm=0) (eq : u*vm-v*um=h*j) :
    j-t*d*dm=0 := by
  apply mul_left_cancel₀ hh
  rw [mul_zero]
  have vv : v = -(w*d) := by linarith
  have uu : um = w*dm := by linarith
  rw [cross, vv, uu] at eq
  linear_combination -(eq) + d*dm*power

/-- Leading coefficient and linear coefficient in the saturated case. -/
theorem saturated (q p d j z : ℚ) (hd : d ≠ 0)
    (lead : j=4*q*p*d) (coeff : j*z=d^2) :
    4*q*p*z=d := by
  apply mul_right_cancel₀ hd
  rw [lead] at coeff
  linear_combination coeff

/-- A sum of an odd number of odd integers is odd. -/
theorem oddSum (l : List ℤ) (h : ∀ x ∈ l, x % 2 = 1) :
    l.sum % 2 = (l.length : ℤ) % 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

#print axioms area
#print axioms crossRoot
#print axioms saturated
#print axioms oddSum
end EndpointObstruction
