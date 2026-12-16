import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Tower
open Finset

/-- A term in the telescoped class polynomial. d is its degree in the area.
w is its filtration weight; k is the observation index. -/
inductive Term (k w d : ℕ) : Prop where
  | oddChange (hw : w ≤ k) (hd : 2*d+7 ≤ w) : Term k w d
  | largePartner (hw : w ≤ k) (hd : 2*d+4+4 ≤ w) : Term k w d
  | partnerTwo (hw : w < k) (hd : 2*d+4+2 ≤ w) : Term k w d

theorem loss {k w d : ℕ} (h : Term k w d) :
    2*d+7 ≤ k ∧ (k%2=0 → 2*d+8 ≤ k) := by
  cases h <;> omega

theorem wick_pair (a b k w d : ℕ) (ha : a ≥ 4) (hb : b ≥ 2)
    (hw : w ≤ k) (hd : 2*d+4+min b 4 ≤ w)
    (par : b=2 ∨ b≥4) (top : w=k → b=2 → a=b) :
    Term k w d := by
  rcases par with rfl|hb'
  · apply Term.partnerTwo
    · by_contra he
      have e := top (by omega) rfl
      omega
    · omega
  · exact Term.largePartner hw (by omega)

theorem clipping (j w u d e : ℕ) (he : j%2=0)
    (oddStep : Term (j+3) w d) (evenStep : Term (j+4) u e) :
    2*max d e + 4 ≤ j ∧ 2*max d e + 7 ≤ j+3 := by
  have a := (loss oddStep).1
  have b := (loss evenStep).2 (by omega)
  omega

/-- Intersection t with f newly fixed letters costs t-f units of weight. -/
theorem overlap (i j t f m : ℕ) (h : m+t+f=i+j) (hf : f ≤ t) :
    m+2*f ≤ i+j ∧ (m+2*f=i+j ↔ f=t) := by omega

/-- Solve two adjacent equations. The inputs a, b are the unfitted differences. -/
theorem fit (a b L R m : ℚ) (hm : m ≠ 0) :
    let x := (b-L*a)/m
    let y := R*x-a
    a+y-R*x=0 ∧ b+L*(y-R*x)-m*x=0 := by
  dsimp
  constructor
  · ring
  · field_simp
    ring

theorem adj (X z u v : ℚ) (hz : z ≠ 0) (hs : v-u=z) :
    -176*8*X*z + 16*(v^2-u^2)=0 ↔ v+u=88*X := by
  rw [sq_sub_sq, hs]
  constructor
  · intro h
    apply mul_left_cancel₀ hz
    linarith only [h]
  · intro h
    rw [h]
    ring

/-- Binomial basis version of the exact fourth-moment constraint. -/
theorem lattice (n b c d : ℤ) :
    (24*d+48*c+29*b+5*n)-(8*n+165)*(b+n) =
      8*(3*(d+2*c-n)-(n+17)*(b+n)) := by ring

theorem repair (n b c d P q : ℤ)
    (h : 3*(d+2*c-n)-(n+17)*(b+n) = 3*P*q) :
    3*((d-P*q)+2*c-n)-(n+17)*(b+n)=0 := by linarith

/-- An isolated Prouhet block changes the selected coefficient without
    changing the total number of occupied positions. -/
theorem switchMod (P a b k : ℕ) :
    (a+P*k+b)%P = (a+b)%P := by
  rw [show a+P*k+b=a+b+P*k by omega, Nat.add_mul_mod_self_left]

theorem triangular (n : ℕ) (p : ℤ) (hp : p ≠ 0) (q a b : ℕ → ℤ)
    (h : ∀ i ≤ n, a i = p*q i + ∑ j ∈ range i, b (i-j)*q j)
    (zero : ∀ i < n, a i = 0) : p ∣ a n := by
  have e : ∀ i < n, q i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have g := h i hi.le
      rw [zero i hi, sum_eq_zero (fun j hj => by
        have k := mem_range.mp hj
        rw [ih j k (k.trans hi), mul_zero]),add_zero] at g
      exact (mul_eq_zero.mp g.symm).resolve_left hp
  refine ⟨q n, ?_⟩
  rw [h n le_rfl, sum_eq_zero (fun j hj => by rw [e j (mem_range.mp hj), mul_zero]),add_zero]
end Tower
#print axioms Tower.loss
#print axioms Tower.wick_pair
#print axioms Tower.clipping
#print axioms Tower.overlap
#print axioms Tower.fit
#print axioms Tower.adj
#print axioms Tower.lattice
#print axioms Tower.repair
#print axioms Tower.switchMod
#print axioms Tower.triangular

namespace Tower
/-- No radius-preserving change on the nonzero second / fourth branch.
    Input relations are the triangular character conversion and fitted order 7. -/
theorem rigidity (x d u z v t : ℚ) (ux : u = 2*x) (dz : z = 4*d)
    (fit7 : v = 8*x*d) (tri7 : t = 7*v + 56*x*d)
    (sameOdd : t = 0) : u=0 ∨ z=0 := by
  have e : t = 112*x*d := by rw [tri7, fit7]; ring
  rw [sameOdd] at e
  have hz := mul_eq_zero.mp e.symm
  rcases hz with h|h
  · left
    rw [ux, (mul_eq_zero.mp h).resolve_left (by norm_num), mul_zero]
  · right
    rw [dz, h, mul_zero]
end Tower
#print axioms Tower.rigidity
