import CoreCollision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NthRewrite

namespace CoreCollision
open Finset

/-- At a tie, either the odd position is below p (possible only
starting with p=11 among odd primes), or the indices are complementary. -/
theorem tie {p i j H : ℕ} (hp : 2 ≤ p)
    (li : 2 ≤ i) (lj : 2 ≤ j) (ei : i%2=0) (ej : j%2=0)
    (si : i < p ∨ p ∣ i+1) (sj : j < p ∨ p ∣ j+1)
    (ah : H%2=1) (pos : H < p ∨ p ∣ H)
    (same : H = if i=j then i+j else i+j+1) :
    (7 ≤ H ∧ H < p) ∨ (H=p ∧ i+j=p-1 ∧ i ≠ j) := by
  split at same
  · omega
  · have l : 7 ≤ H := by omega
    rcases pos with hh|hd
    · exact Or.inl ⟨l,hh⟩
    right
    have hlow := Nat.le_of_dvd (show 0 < H by omega) hd
    have small : i < p ∧ j < p := by
      rcases si with a|a <;> rcases sj with b|b
      · exact ⟨a,b⟩
      · have h : p ∣ i := (Nat.dvd_add_iff_left b).mpr (by rwa [← Nat.add_assoc, ← same])
        have := Nat.le_of_dvd (show 0 < i by omega) h
        omega
      · have h : p ∣ j := (Nat.dvd_add_iff_right a).mpr (by rwa [show i+1+j=H by omega])
        have := Nat.le_of_dvd (show 0 < j by omega) h
        omega
      · have h : p ∣ H+1 := by rw [show H+1=i+1+(j+1) by omega]; exact dvd_add a b
        have h' := (Nat.dvd_add_iff_right hd).mpr h
        have := Nat.dvd_one.mp h'
        omega
    have mult := Nat.le_of_dvd (show 0 < H by omega) hd
    by_cases ht : p = H
    · omega
    · have hs := Nat.dvd_sub hd (dvd_refl p)
      have := Nat.le_of_dvd (show 0 < H-p by omega) hs
      omega

variable {p : ℕ} [Fact p.Prime]

def twiceArea (w c : ZMod p → ℤ) : ℤ :=
  (p:ℤ)*(∑ x, (c x)^2) + 2*∑ x, w x*c x

/-- w gives the centered integer representative of each runner.
Here h is the change in the weighted sum divided by p. -/
theorem area_mod (w c d : ZMod p → ℤ) (h : ℤ)
    (ha : twiceArea w d = twiceArea w c)
    (hw : (∑ x, w x*d x) - (∑ x, w x*c x) = (p:ℤ)*h) :
    2*(h : ZMod p) = ∑ x, ((c x : ZMod p)^2 - (d x : ZMod p)^2) := by
  unfold twiceArea at ha
  have hp : (p:ℤ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hz : 2*h = (∑ x, (c x)^2) - (∑ x, (d x)^2) := by
    apply mul_left_cancel₀ hp
    rw [← mul_assoc, mul_comm (p:ℤ) 2, mul_assoc, ← hw]
    linarith only [ha]
  have hz' := congrArg (fun z : ℤ => (z : ZMod p)) hz
  simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_sum,Int.cast_pow,
    sum_sub_distrib] using hz'

/-- The symmetric difference e=d-c pairs with the symmetric part of
-(c+d). The antisymmetric part makes no contribution to this sum. -/
theorem charge_pair (c d e f : ZMod p → ZMod p)
    (he : ∀ x, e x = d x - c x) (sym : ∀ x, e (-x) = e x)
    (hf : ∀ x, 2*f x = -(c x + d x + c (-x) + d (-x)))
    (ht : (2 : ZMod p) ≠ 0) :
    (∑ x, (c x ^ 2 - d x ^ 2)) = ∑ x, e x * f x := by
  have h : (∑ x, (c (-x)^2 - d (-x)^2)) = ∑ x, (c x^2 - d x^2) :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => c x^2 - d x^2)
  apply mul_left_cancel₀ ht
  rw [two_mul, ← h]
  nth_rw 1 [h]
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro x _
  have hs : d (-x) - c (-x) = d x - c x := by rw [← he, ← he, sym]
  rw [mul_left_comm, hf, he]
  have hd : d (-x) = d x - c x + c (-x) := sub_eq_iff_eq_add.mp hs
  rw [hd]
  ring

/-- Arithmetic part of the first-difference argument for two equally
sized cores. The grading hypotheses on e and f are genuine hypotheses. -/
theorem charge_collision (w c d : ZMod p → ℤ) (h : ℤ)
    (ha : twiceArea w d = twiceArea w c)
    (hw : (∑ x, w x*d x) - (∑ x, w x*c x) = (p:ℤ)*h)
    (e f : ZMod p → ZMod p)
    (he : ∀ x, e x = (d x : ZMod p) - c x) (sym : ∀ x, e (-x) = e x)
    (hf : ∀ x, 2*f x = -((c x : ZMod p) + d x + c (-x) + d (-x)))
    (ht : (2 : ZMod p) ≠ 0) (i j : ℕ) (hi : 0 < i)
    (top : i+j=p-1) (me : ∀ k < i, moment e k = 0) (mf : ∀ k < j, moment f k = 0)
    (ei : moment e i ≠ 0) (fj : moment f j ≠ 0) :
    (h : ZMod p) + moment e i * moment f j ≠ 0 := by
  apply no_cancellation e f i j hi top me mf ei fj
  exact (area_mod w c d h ha hw).trans
    (charge_pair (fun x => c x) (fun x => d x) e f he sym hf ht)
end CoreCollision
#print axioms CoreCollision.tie
#print axioms CoreCollision.charge_collision

namespace CoreCollision
/-- If the first r positive even moments vanish in both directions,
no smaller odd tie can occur at primes up to 4*r+7. -/
theorem cutoff {p i j H r : ℕ} (hp : 2 ≤ p) (small : p ≤ 4*r+7)
    (li : 2*r+2 ≤ i) (lj : 2*r+2 ≤ j) (ei : i%2=0) (ej : j%2=0)
    (si : i < p ∨ p ∣ i+1) (sj : j < p ∨ p ∣ j+1)
    (ah : H%2=1) (pos : H < p ∨ p ∣ H)
    (same : H = if i=j then i+j else i+j+1) :
    H=p ∧ i+j=p-1 ∧ i ≠ j := by
  rcases tie hp (by omega : 2 ≤ i) (by omega : 2 ≤ j) ei ej si sj ah pos same with hs|hs
  · split at same <;> omega
  · exact hs
end CoreCollision
#print axioms CoreCollision.cutoff
