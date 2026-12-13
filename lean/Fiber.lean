import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace YoungFiber
-- Each pair of distinct candidates lies strictly across its common midpoint.
theorem bit_injective {α : Type*} (v : α → ℚ) (s : ℚ)
    (hp : ∀ a b, a ≠ b → v a ≠ v b ∧ v a + v b = s) :
    Function.Injective (fun a => decide (s ≤ 2*v a)) := by
  intro a b e
  by_contra h
  obtain ⟨hne,hs⟩ := hp a b h
  apply hne
  by_cases ha : s ≤ 2*v a
  · have hb : s ≤ 2*v b := by simpa [ha] using e
    linarith
  · have hb : ¬ s ≤ 2*v b := by simpa [ha] using e
    linarith

theorem atMostTwo {α : Type*} (v : α → ℚ) (s : ℚ)
    (hp : ∀ a b, a ≠ b → v a ≠ v b ∧ v a + v b = s)
    (a b c : α) : a=b ∨ b=c ∨ c=a := by
  by_contra! h
  obtain ⟨_,hab⟩ := hp a b h.1
  obtain ⟨_,hbc⟩ := hp b c h.2.1
  exact (hp c a h.2.2).1 (by linarith)

theorem reflected (r q c u v : ℚ) (h : v+u=r^2*(5*r+12)*c)
    (hQ : q=r+2) (hD : v ≠ u) :
    (2*u-r^2*(4*q+r+4)*c)*(2*v-r^2*(4*q+r+4)*c)<0 := by
  have hp : 0 < (v-u)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hD)
  subst q
  rw [show r^2*(4*(r+2)+r+4)*c=v+u by rw [h];ring]
  nlinarith
#print axioms bit_injective
#print axioms atMostTwo
#print axioms reflected
end YoungFiber

namespace YoungFiber
-- a witness showing why the new necessary congruence adds a factor of 3
theorem adjacentTwo (n D : ℤ) (h90 : 90 ∣ D) (h12 : 12 ∣ D)
    (hnew : 270 ∣ D*(3*n-251)) : 540 ∣ D := by
  obtain ⟨u, hu⟩ := h90
  obtain ⟨v, hv⟩ := h12
  obtain ⟨w, hw⟩ := hnew
  have e : 27 ∣ D := by
    refine ⟨10*w*(1-3*(n-84)+9*(n-84)^2)-D*(n-84)^3, ?_⟩
    linear_combination (1-3*(n-84)+9*(n-84)^2) * hw
  obtain ⟨z,hz⟩ := e
  omega
end YoungFiber
#print axioms YoungFiber.adjacentTwo
