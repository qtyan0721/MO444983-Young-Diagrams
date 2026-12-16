import TwoSteps
import Fiber

/- Algebraic part of the window theorem. An element of α denotes one oriented
   representative in a common observation fibre. The witness hypothesis is
   discharged by the character calculation in the paper, outside Lean. -/
namespace WindowFiber
open SupportGap

variable {α : Type*}

/-- The support calculation supplies two consecutive equations at the first
    hidden discrepancy. The cycle length q can initially depend on the pair. -/
def Witnesses (r c : ℚ) (v : α → ℚ → ℚ) : Prop :=
  ∀ a b, a ≠ b → ∃ q T : ℚ, 0 < q ∧ v b q ≠ v a q ∧
    T - r*q*(c*(v b q-v a q)) = 0 ∧
    -merge r q*T + (triple r q + twoPairs r q - splitWeight r q)*(c*(v b q-v a q)) +
       (if q = r+2 then q*((v b q)^2-(v a q)^2)/2 else 0) = 0

theorem adjacent {r c : ℚ} {v : α → ℚ → ℚ}
    (hr : 0 < r) (hc : c ≠ 0) (hw : Witnesses r c v)
    (a b : α) (hne : a ≠ b) :
    v a (r+2) ≠ v b (r+2) ∧
    v a (r+2) + v b (r+2) = r^2*(5*r+12)*c := by
  obtain ⟨q, T, hq, hd, first, second⟩ := hw a b hne
  obtain ⟨e, s⟩ := SupportGap.obstruction r q c (v a q) (v b q) T hr hq hc hd first second
  subst q
  exact ⟨Ne.symm hd, (add_comm _ _).trans s⟩

theorem atMostTwo {r c : ℚ} {v : α → ℚ → ℚ}
    (hr : 0 < r) (hc : c ≠ 0) (hw : Witnesses r c v)
    (a b d : α) : a = b ∨ b = d ∨ d = a :=
  YoungFiber.atMostTwo (fun x => v x (r+2)) (r^2*(5*r+12)*c)
    (adjacent hr hc hw) a b d

theorem oneBit {r c : ℚ} {v : α → ℚ → ℚ}
    (hr : 0 < r) (hc : c ≠ 0) (hw : Witnesses r c v) :
    Function.Injective (fun x => decide (r^2*(5*r+12)*c ≤ 2*v x (r+2))) :=
  YoungFiber.bit_injective (fun x => v x (r+2)) (r^2*(5*r+12)*c)
    (adjacent hr hc hw)

theorem withinWindow (r q L : ℕ) (hr : r % 2 = 0) (hq : q % 2 = 0)
    (hlt : r < q) (h : q ≤ L) : r + q + 2 ≤ 2*L := by omega

#print axioms adjacent
#print axioms atMostTwo
#print axioms oneBit
#print axioms withinWindow
end WindowFiber

namespace WindowFiber
/-- If the sum of the normalized row and column endpoint counts has
    difference 2*c*Δv at the hidden support, it separates this fibre. -/
theorem endpointInjective {α : Type*} {r c : ℚ} {v : α → ℚ → ℚ}
    (hr : 0 < r) (hc : c ≠ 0) (hw : Witnesses r c v)
    (rowCol : α → ℚ)
    (h : ∀ a b, a ≠ b →
      rowCol b - rowCol a = 2*c*(v b (r+2) - v a (r+2))) :
    Function.Injective rowCol := by
  intro a b he
  by_contra hn
  have hv := (adjacent hr hc hw a b hn).1
  have nz := mul_ne_zero (mul_ne_zero (show (2 : ℚ) ≠ 0 by norm_num) hc)
    (sub_ne_zero.mpr (Ne.symm hv))
  exact nz ((h a b hn).symm.trans (sub_eq_zero.mpr he.symm))
#print axioms endpointInjective
end WindowFiber
