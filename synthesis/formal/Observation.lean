import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Normalization and passage between the two ends of a chain.
   The differential-poset identity is a paper input here. -/
namespace YoungObservation
open Finset

def convolve (I g : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ range (j+1), j.choose i * I (j-i) * g i

theorem prefix_iff (I g h : ℕ → ℕ) (hi : I 0 = 1) (K : ℕ) :
    (∀ j ≤ K, convolve I g j = convolve I h j) ↔ ∀ j ≤ K, g j = h j := by
  constructor
  · intro H j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have e := H j hj
      unfold convolve at e
      rw [sum_range_succ, sum_range_succ] at e
      simp only [Nat.choose_self, Nat.sub_self, hi, Nat.one_mul] at e
      have low : (∑ i ∈ range j, j.choose i * I (j-i) * g i) =
          ∑ i ∈ range j, j.choose i * I (j-i) * h i := by
        refine sum_congr rfl ?_
        intro i hmem
        have hij := mem_range.mp hmem
        rw [ih i hij (le_trans (Nat.le_of_lt hij) hj)]
      rw [low] at e
      exact Nat.add_left_cancel e
  · intro H j hj
    unfold convolve
    refine sum_congr rfl ?_
    intro i hmem
    have hij := mem_range.mp hmem
    rw [H i (by omega)]

def Last (g : ℕ → ℕ) (n : ℕ) : Prop :=
  g n ≠ 0 ∧ ∀ j, n < j → g j = 0

theorem area_and_dimension (I g h : ℕ → ℕ) (hi : I 0 = 1)
    (n m : ℕ) (hg : Last g n) (hh : Last h m)
    (e : ∀ j, convolve I g j = convolve I h j) :
    n = m ∧ g n = h m ∧ g = h := by
  have eq : g = h := funext fun j =>
    (prefix_iff I g h hi j).mp (fun i _ => e i) j (le_refl j)
  subst h
  have en : n = m := by
    rcases lt_trichotomy n m with hlt | he | hgt
    · exact False.elim (hh.1 (hg.2 _ hlt))
    · exact he
    · exact False.elim (hg.1 (hh.2 _ hgt))
  exact ⟨en, congrArg g en, rfl⟩

/-- Algebra behind the exact discrepancy of the reciprocal family.
    The input equations are the content identity and the first join count. -/
theorem first_gap (r q D T b : ℤ) (hr : r ≠ 0) (hq : q ≠ 0) (hd : D ≠ 0)
    (content : T + r*q*D = 0) (joinCount : b = T - r*q*D) :
    b = -2*r*q*D ∧ b ≠ 0 := by
  have e : b = -2*r*q*D := by linarith
  refine ⟨e, ?_⟩
  rw [e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hr) hq) hd

#print axioms prefix_iff
#print axioms area_and_dimension
#print axioms first_gap
end YoungObservation
