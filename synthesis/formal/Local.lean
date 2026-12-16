import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring

namespace CornerLocal
open Polynomial

/-- Two rational functions with a fixed common factor in their denominators.
The cross product of the remaining fractions is divisible by X^N when
the first N Taylor coefficients agree. -/
theorem pade {K : Type*} [Field K] (a b c d : K[X]) (k l : ℕ)
    (hl : l ≤ k) (ha : a.natDegree < 2*k) (hc : c.natDegree < 2*k)
    (hb : b.natDegree ≤ 2*k - 2*l) (hd : d.natDegree ≤ 2*k - 2*l)
    (h : (X : K[X]) ^ (4*k - 2*l) ∣ a*d - c*b) :
    a*d = c*b := by
  by_contra ne
  have h1 := natDegree_le_of_dvd h (sub_ne_zero.mpr ne)
  rw [natDegree_X_pow] at h1
  have h2 := natDegree_sub_le (a*d) (c*b)
  have h3 := natDegree_mul_le (p := a) (q := d)
  have h4 := natDegree_mul_le (p := c) (q := b)
  omega

variable {R : Type*} [CommRing R]

def squareValue (h x y z u v : R) := h + v*x + u*y + u*v*z

/-- The numerator uses each of the four values at most once in each monomial. -/
def cub (a b c d : R) := a*b*(c-d) - c*d*(a-b)

theorem cubic (h x y z u v : R) :
    cub (squareValue h x y z u v) (squareValue h x y z (-u) v)
        (squareValue h x y z u (-v)) (squareValue h x y z (-u) (-v)) =
    4*u*v*(2*h*x*y - h^2*z - v^2*x^2*z - u^2*y^2*z + u^2*v^2*z^3) := by
  unfold cub squareValue
  ring

theorem quadratic (h x y z u v : R) :
    squareValue h x y z u v * squareValue h x y z (-u) (-v) -
    squareValue h x y z (-u) v * squareValue h x y z u (-v) =
    4*u*v*(h*z - x*y) := by
  unfold squareValue
  ring

/-- Equality of opposite edge products forces equality of opposite factors
over a ring with nilpotents, assuming only the indicated cancellations. -/
theorem opposite (a b c d : R)
    (e : a*b = c*d) (f : a*c = b*d)
    (bc : ∀ t : R, b*c*t = 0 → t = 0)
    (ad : ∀ t : R, a*d*t = 0 → t = 0)
    (sa : ∀ t : R, (a+d)*t = 0 → t = 0)
    (sb : ∀ t : R, (b+c)*t = 0 → t = 0) : a = d ∧ b = c := by
  constructor
  · apply sub_eq_zero.mp
    apply sa
    apply bc
    calc
      _ = (a*b)*(a*c) - (c*d)*(b*d) := by ring
      _ = 0 := by rw [e, f, sub_self]
  · apply sub_eq_zero.mp
    apply sb
    apply ad
    calc
      _ = (a*b)*(b*d) - (c*d)*(a*c) := by ring
      _ = 0 := by rw [e, f, sub_self]

theorem diagonal (a b c d : ℕ) (h : a+c=b+d) (g : a+d=b+c) :
    a=b ∧ c=d := by omega

theorem slots (a c r i j : ℕ) (h : r ≤ a) (k : r ≤ c)
    (x : i ≤ a+r) (y : j ≤ c+r) (u : a+c ≤ max i j) :
    min a c = r := by omega

theorem noTwo {K : Type*} [Field K] (x y : K) (h : (2:K) ≠ 0)
    (p : x+y=0) (q : x-y=0) : x=0 ∧ y=0 := by
  have e : x=y := sub_eq_zero.mp q
  rw [← e, ← two_mul] at p
  have z := (mul_eq_zero.mp p).resolve_left h
  exact ⟨z, e.symm.trans z⟩

#print axioms pade
#print axioms cubic
#print axioms quadratic
#print axioms opposite
#print axioms diagonal
#print axioms slots
#print axioms noTwo
end CornerLocal
