import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Comparison of two solutions to the sparse moment equations.
K and the fixed observations have already been matched. -/
namespace Residual
variable {F : Type} [Field F]
def cross (x k a l h z u : F) : F :=
  (1+h*u)*(1+k*u^2-8*x*u^3+(a+z)*u^4)-2*x*l*u^5

theorem sparse_unique {x k a b l h j z : F}
    (unit : (608:F)*x ≠ 0)
    (sq : (2:F)*x*l*h^2=(2:F)*x*l*j^2)
    (twelve : h^2=j^2 → (608:F)*x*a=(608:F)*x*b)
    (degenerate : l=0 → (608:F)*x*a=(608:F)*x*b)
    (thirteen : h^2=j^2 → a=b → (16:F)*x^2*l*h=(16:F)*x^2*l*j)
    (u : F) :
    cross x k a l h z u * cross x k b l j (-z) u =
    cross x k b l j z u * cross x k a l h (-z) u := by
  by_cases hl : l=0
  · have ha := mul_left_cancel₀ unit (degenerate hl)
    rw [hl,ha]
    unfold cross
    ring
  have nx := right_ne_zero_of_mul unit
  have n16 : (16:F) ≠ 0 := by
    intro he
    apply unit
    rw [show (608:F)=38*16 by ring,he]
    ring
  have n2 : (2:F) ≠ 0 := by
    intro he
    apply n16
    rw [show (16:F)=8*2 by ring,he]
    ring
  have hs := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero n2 nx) hl) sq
  have ha := mul_left_cancel₀ unit (twelve hs)
  have hj := mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero n16 (pow_ne_zero 2 nx)) hl) (thirteen hs ha)
  rw [ha,hj]

theorem pivot {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p) (ex : p ≠ 19)
    {x : ZMod p} (hx : x ≠ 0) : (608:ZMod p)*x ≠ 0 := by
  apply mul_ne_zero _ hx
  intro h
  have pp : p.Prime := Fact.out
  have dv : p ∣ 2^5*19 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)
  rcases pp.dvd_mul.mp dv with w|w
  · have := Nat.le_of_dvd (by decide : 0<2) (pp.dvd_of_dvd_pow w)
    omega
  · exact ex ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 19)).mp w)
end Residual
