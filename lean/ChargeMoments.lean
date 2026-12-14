import Mathlib.FieldTheory.Finite.Basic
import HookFilter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Finite-field ingredients for charge recovery in MO 444983.
The charge is indexed by the centered residues. All moments below are
computed in the field. No upper bound on the size of a partition is used.
-/
namespace ChargeMoments
open Finset
variable {p : ℕ} [Fact p.Prime]

def moment (c : ZMod p → ZMod p) (j : ℕ) : ZMod p :=
  ∑ x, c x * x ^ j

theorem kernel (x y : ZMod p) :
    ∑ i ∈ range p, x ^ i * y ^ (p-1-i) = if x = y then 0 else 1 := by
  by_cases h : x = y
  · subst y
    rw [geom_sum₂_self, ZMod.natCast_self, zero_mul, if_pos rfl]
  rw [if_neg h]
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [geom_sum₂_mul, ZMod.pow_card, ZMod.pow_card, one_mul]

theorem invert (c : ZMod p → ZMod p) (hc : ∑ x, c x = 0) (y : ZMod p) :
    (∑ i ∈ range p, moment c i * y ^ (p-1-i)) = -c y := by
  unfold moment
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, kernel]
  calc
    _ = ∑ x, (c x - if x = y then c x else 0) := by
        apply sum_congr rfl
        intro x _
        split <;> simp
    _ = _ := by rw [sum_sub_distrib, hc]; simp

theorem reconstruct {c d : ZMod p → ZMod p}
    (hc : ∑ x, c x = 0) (hd : ∑ x, d x = 0)
    (same : ∀ j, 1 ≤ j → j < p → moment c j = moment d j) : c = d := by
  funext y
  apply neg_injective
  rw [← invert c hc, ← invert d hd]
  apply sum_congr rfl
  intro i hi
  cases i with
  | zero => simp [moment, hc, hd]
  | succ i => rw [same _ (Nat.succ_pos i) (mem_range.mp hi)]

theorem pairing (c d : ZMod p → ZMod p) (hc : ∑ x, c x = 0) :
    (∑ i ∈ range p, moment c i * moment d (p-1-i)) = -∑ x, c x * d x := by
  calc
    _ = ∑ y, d y * (∑ i ∈ range p, moment c i * y ^ (p-1-i)) := by
      simp only [show ∀ k, moment d k = ∑ y, d y * y ^ k from fun _ => rfl, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp_rw [invert c hc, mul_neg, mul_comm (d _) (c _), sum_neg_distrib]

/-- Work over F11 once the orientation at the second moment is fixed.
These two equations are the degree 7 and 8 log identities, after
subtraction. The conclusion gives the only possible competing fourth
moment. -/
abbrev F := ZMod 11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
theorem alternate (n x r s u v : F)
    (h7 : 8*u + 9*x*r = 8*v + 9*x*s)
    (h8 : 7*r^2 + x*r + 10*n*x*r + 7*u = 7*s^2 + x*s + 10*n*x*s + 7*v) :
    r = s ∨ r + s = 8*n*x := by
  have hc : (11:F) = 0 := by decide
  apply or_iff_not_imp_left.mpr
  intro ne
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (r-s)*(r+s-8*n*x) = 0 by
    linear_combination (4:F)*h7 + (8:F)*h8 - (5*(r^2-s^2)+4*x*(r-s)+8*n*x*(r-s)+8*(u-v))*hc)).resolve_left (sub_ne_zero.mpr ne)

/-- At a common fourth moment the possible degree 9 tie is impossible.
Here z and w are differences at 6 and 9 respectively. -/
theorem no_ninth (x z w : F) (hx : x ≠ 0)
    (h9 : 5*w + 9*x*z = 0) (h10 : 5*x*z + 6*w = 0) : z = 0 ∧ w = 0 := by
  have hc : (11:F) = 0 := by decide
  have a : x*z = 0 := by linear_combination (4:F)*h9 + (4:F)*h10 - (4*w+5*x*z)*hc
  have b : w = 0 := by linear_combination (9:F)*h9 - (4:F)*a - (4*w+7*x*z)*hc
  exact ⟨(mul_eq_zero.mp a).resolve_left hx,b⟩

end ChargeMoments
