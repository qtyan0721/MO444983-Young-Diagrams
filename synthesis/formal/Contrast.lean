import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Contrast
section
variable {K : Type} [CommRing K]

theorem removeAverage (a b c e f g j k x d p r h v : K)
    (one : a*x*p + b*v*d + c*x*d = 0)
    (two : e*x*p + f*v*d + g*x*d + j*h*d + k*x*r = 0) :
    (a*f-b*e)*x*p - b*k*x*r = ((b*g-c*f)*x+b*j*h)*d := by
  have t : (a*f-b*e)*x*p - b*k*x*r - ((b*g-c*f)*x+b*j*h)*d = 0 := by
    calc
      _ = f*(a*x*p+b*v*d+c*x*d)-b*(e*x*p+f*v*d+g*x*d+j*h*d+k*x*r) := by ring
      _ = 0 := by rw [one,two]; ring
  exact sub_eq_zero.mp t

theorem move (A C J s d p r g h q : K)
    (eq : A*p+C*r=J*d) : A*p+C*r+g*s^2*(q*d)+h*s^4*d =
    (J+g*s^2*q+h*s^4)*d := by rw [eq]; ring

theorem degreeFour (y : K) :
    (8*y^4-8*y^2+1) = 2*(2*y^2-1)^2-1 := by ring

theorem degreeThree (y : K) :
    1-(4*y^3-3*y)^2=(1-y^2)*(4*y^2-1)^2 := by ring

set_option maxHeartbeats 600000 in
theorem derivative (A C m d y : K) :
    8*(10*C*((y-m)^4-d^2*(y-m)^2)+
       (8*A+40*C*m)*(y-m)^3) + 10*C*d^4 -
       6*(8*A+40*C*m)*d^2*(y-m) =
    80*C*y^4+64*A*y^3+
    (80*C*(6*m^2-d^2)-24*m*(8*A+40*C*m))*y^2+
    (80*C*(-4*m^3+2*m*d^2)+(24*m^2-6*d^2)*(8*A+40*C*m))*y+
    80*C*(m^4-d^2*m^2)+10*C*d^4+(-8*m^3+6*m*d^2)*(8*A+40*C*m) := by ring

end
theorem integerGap (d : ℤ) (hd : d ≠ 0) (hv : 48 ∣ d) :
    48 ≤ d ∨ d ≤ -48 := by omega

theorem sizeGap (j d : ℚ) (hj : j ≤ -(29/10000))
    (hd : 48 ≤ d ∨ d ≤ -48) (hl : -(12/100) ≤ j*d) (hu : j*d ≤ 12/100) :
    False := by
  rcases hd with h|h
  · nlinarith [mul_nonneg (show 0 ≤ -29/10000-j by linarith)
      (show 0 ≤ d-48 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ -29/10000-j by linarith)
      (show 0 ≤ -48-d by linarith)]
end Contrast
