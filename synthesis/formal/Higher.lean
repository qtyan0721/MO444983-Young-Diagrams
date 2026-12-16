import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Higher

theorem gap (n Q V S C : ℝ) (hq : 79^2 ≤ Q) (hn : n ≤ Q)
    (hc : 0 ≤ C) (hl : 3/2*n^2 ≤ S)
    (hv : V + 4*n-6529/6 = 165/2*Q + 11/6*C)
    (hs : 12*S = 18*n^2 + 6201*n + 1398112 - 960*V) : False := by
  linarith

theorem newton (e₂ e₇ p₂ p₇ p₉ : ℝ) (h₂ : 2*e₂ = -p₂)
    (h₇ : 7*e₇ = p₇) (h₉ : p₉+e₂*p₇-e₇*p₂=0) :
    14*p₉ = 9*p₇*p₂ := by
  linarith only [h₉,congrArg (fun z => z*p₇) h₂,congrArg (fun z => z*p₂) h₇]

theorem force (a b c d : ℝ) (h : a*d-b*c ≠ 0)
    (x y : ℝ) (u : a*x+b*y=0) (v : c*x+d*y=0) : x=0 ∧ y=0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*d-b*c)*x=0 by
      linear_combination d*u - b*v)).resolve_left h
  · apply (mul_eq_zero.mp (show (a*d-b*c)*y=0 by
      linear_combination a*v - c*u)).resolve_left h
#print axioms gap
#print axioms newton
#print axioms force
end Higher
