import Mathlib.Tactic.Ring

namespace CornerLift
variable {R : Type*} [CommRing R]

/-- Insert a row multiplicity correction that only sees width two minus width one. -/
theorem area_shift (h₁ h₂ b₁ b₂ m j y : R) :
    (h₁+(j-2*y)*m)*b₁ + (h₂+y*m)*(b₁+b₂) =
    h₁*b₁+h₂*(b₁+b₂)+m*(j*b₁+y*(b₂-b₁)) := by ring

theorem balance (A B m q r j y z L : R)
    (h : B - A = m*(j*L + r)) (e : q*y - z = r) :
    A + m*(j*L+y*q) = B + m*z := by
  rw [← e] at h
  calc
    _ = A + m*(j*L + (q*y - z)) + m*z := by ring
    _ = _ := by rw [← h]; ring

/-- Two shifted simple poles give the desired mixed double pole. -/
theorem doublePole (P x y q z d : R) (h : x*d = 2*z) :
    -(2*P^2*x*(P*y*q-P^2*d) + 2*P^2*y*(-P*x*q)) = 4*P^4*z := by
  calc
    _ = 2*P^4*(x*d) := by ring
    _ = _ := by rw [h]; ring

/-- The leading triple-pole coefficient, reduced modulo the odd prime. -/
theorem triplePole (x y q z : R) (h : q^2*x*y*(x+y) + 2*z = 0) :
    -(2*x*(y*q)^2 + 2*y*(-x*q)^2) = 4*z := by
  calc
    _ = 4*z - 2*(q^2*x*y*(x+y) + 2*z) := by ring
    _ = _ := by rw [h];ring

theorem localChecks :
    (10^2*13*17*(13+17) + 2*28 : ℤ) % 29 = 0 ∧
    (12^2*22*(-6)*(22-6) + 2*(-12) : ℤ) % 29 = 0 ∧
    (10^2*22*8*(22+8) + 2*16 : ℤ) % 29 = 0 ∧
    (4*23*21 - 19*4 : ℤ) % 29 = 0 ∧
    (3*25^2+42*25+23 : ℕ) % 29 = 19 := by decide

#print axioms area_shift
#print axioms balance
#print axioms doublePole
#print axioms triplePole
#print axioms localChecks
end CornerLift
