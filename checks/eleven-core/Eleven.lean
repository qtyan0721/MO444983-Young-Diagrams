import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Arithmetic lemmas used in the eleven-core note.
The interpolation equations and the finite search are checked separately.
-/
namespace Eleven
open Finset
variable {p : ℕ} [Fact p.Prime]
def moment (c : ZMod p → ZMod p) (k : ℕ) := ∑ x, c x * x ^ k

/-- Inversion, also at x=0. The input has zero total charge. -/
theorem invert (c : ZMod p → ZMod p) (hz : ∑ x, c x = 0) (x : ZMod p) :
    (∑ i ∈ range p, moment c i * x^(p-1-i)) = -c x := by
  have kernel (y : ZMod p) :
      (∑ i ∈ range p, y ^ i * x ^ (p - 1 - i)) = if y=x then 0 else 1 := by
    split
    · next eq => subst y; rw [geom_sum₂_self]; simp
    · next ne =>
      apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
      rw [(Commute.all y x).geom_sum₂_mul, ZMod.pow_card, ZMod.pow_card, one_mul]
  simp only [moment, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, kernel]
  have h (y : ZMod p) : c y * (if y=x then (0 : ZMod p) else 1) =
      c y - if y=x then c x else 0 := by
    by_cases he : y=x <;> simp [he]
  simp_rw [h, sum_sub_distrib]
  simp [hz]

theorem injective (c d : ZMod p → ZMod p)
    (hc : ∑ x, c x = 0) (hd : ∑ x, d x = 0)
    (hm : ∀ i < p, moment c i = moment d i) : c = d := by
  funext x
  apply neg_injective
  rw [← invert c hc x, ← invert d hd x]
  exact sum_congr rfl fun i hi => by rw [hm i (mem_range.mp hi)]

/-- At the exceptional denominator p, reduction of the area term
adds half of the complementary-moment convolution. -/
theorem area_correction (c : ZMod p → ZMod p) (hz : ∑ x, c x = 0) :
    (∑ i ∈ range p, moment c i * moment c (p-1-i)) = -∑ x, c x ^ 2 := by
  simp only [show ∀ i, moment c (p-1-i) = ∑ x, c x * x^(p-1-i) from fun i => rfl, mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  simp_rw [mul_left_comm (moment c _) (c x), ← mul_sum, invert c hz x]
  ring

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- No degree-nine tie can persist past degree ten when the
degree-four moments agree and the second moment is nonzero. -/
theorem ninth (x u v : ZMod 11) (hx : x ≠ 0)
    (h9 : 9*x*u+5*v=0) (h10 : 5*x*u+6*v=0) : u=0 ∧ v=0 := by
  have h7 : (7 : ZMod 11) ≠ 0 := by decide
  have h : 7*(x*u)=0 := by
    calc
      _ = 6*(9*x*u+5*v)-5*(5*x*u+6*v) := by
        have he : (29 : ZMod 11) = 7 := by decide
        rw [← he]; ring
      _ = 0 := by rw [h9,h10]; ring
  have hu := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h7)).resolve_left hx
  rw [hu,mul_zero,zero_add] at h9
  exact ⟨hu,(mul_eq_zero.mp h9).resolve_left (by decide)⟩

/-- Consequence of a common orientation or simultaneous sign reversal
for the second and fourth charge moments of two diagrams. -/
theorem content (X A B : ZMod 11)
    (ori : 4*A+X=4*B+X ∨ (2*X= -(2*X) ∧ 4*A+X= -(4*B+X))) :
    X*(A-B)=0 := by
  have h4 : (4 : ZMod 11) ≠ 0 := by decide
  rcases ori with h|⟨h,_⟩
  · have he := mul_left_cancel₀ h4 (add_right_cancel h)
    rw [he,sub_self,mul_zero]
  · have he : 4*X=0 := by
      calc
        _ = 2*X + 2*X := by ring
        _ = 0 := by nth_rw 1 [h]; ring
    rw [(mul_eq_zero.mp he).resolve_left h4,zero_mul]
end Eleven
#print axioms Eleven.invert
#print axioms Eleven.injective
#print axioms Eleven.area_correction
#print axioms Eleven.ninth
#print axioms Eleven.content
