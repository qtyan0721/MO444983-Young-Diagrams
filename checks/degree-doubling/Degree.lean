import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

open Polynomial Finset
namespace ChargeList

/-- When the second moment is nonzero the first power of two
whose weight exceeds the prime in the exceptional branch is four. -/
theorem crosses_four {p q : ℕ} (large : 6 ≤ q) (eq : 2*p = 4*q+2+4) :
    let d := q-4
    8+2*d < p ∧ p < 8+4*d ∧ 8+4*d ≤ 2*p-2 := by
  dsimp
  omega

/-- Doubling a weight that lies below p never exceeds the logarithm range. -/
theorem in_range {p r d t : ℕ} (h : 2*r+4+t*d < p) :
    2*r+4+(2*t)*d ≤ 2*p-2 ∧ r+2+t*d < p := by
  rw [mul_assoc]
  omega

variable {K : Type*} [Field K]
theorem square_survives (c a : K) (hc : c ≠ 0) (ha : a ≠ 0) :
    c*a^2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 ha)

/-- A nonzero diagonal square plus lower-degree terms doubles the degree. -/
theorem double_degree (Q R : K[X]) (c : K) (hc : c ≠ 0)
    (hr : R.natDegree < 2*Q.natDegree) :
    (C c * Q^2 + R).natDegree = 2*Q.natDegree := by
  have h : (C c * Q^2).natDegree = 2*Q.natDegree := by
    rw [natDegree_C_mul hc,natDegree_pow]
  rw [natDegree_add_eq_left_of_natDegree_lt (h.symm ▸ hr : R.natDegree < (C c * Q^2).natDegree), h]

/-- Two possible adjacent seeds, each reduced to roots in one field coordinate. -/
theorem list_bound [DecidableEq K] {α : Type*} (S : Finset α) (a b : α → K)
    (F : K → K[X]) (d : ℕ) (hseed : (S.image a).card ≤ 2)
    (hdeg : ∀ x ∈ S.image a, (F x).natDegree ≤ d)
    (hnz : ∀ x ∈ S.image a, F x ≠ 0)
    (hroot : ∀ i ∈ S, (F (a i)).IsRoot (b i))
    (hinj : Set.InjOn (fun i => (a i,b i)) (S : Set α)) :
    S.card ≤ 2*d := by
  classical
  let L := fun x => ((F x).roots.toFinset.image (fun y => (x,y)))
  have hsize : ∀ x ∈ S.image a, (L x).card ≤ d := by
    intro x hx
    exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' (F x)).trans (hdeg x hx)))
  have hmaps : Set.MapsTo (fun i => (a i,b i)) (S : Set α)
      (↑((S.image a).biUnion L)) := by
    intro i hi
    have ha := mem_image_of_mem a (show i ∈ S from hi)
    exact mem_biUnion.mpr ⟨a i,ha,mem_image.mpr ⟨b i,
      Multiset.mem_toFinset.mpr ((mem_roots (hnz _ ha)).mpr (hroot i hi)),rfl⟩⟩
  exact (card_le_card_of_injOn _ hmaps hinj).trans
    ((card_biUnion_le_card_mul _ _ _ hsize).trans (Nat.mul_le_mul_right d hseed))

/-- At r=2 the cubic lies beyond the final odd pivot except at p=19. -/
theorem cubic_index {p q : ℕ} (h : 8 ≤ q) (eq : 2*p = 4*q+6)
    (even : q % 2 = 0) :
    let d := q-4
    p = 19 ∨ (p ≤ 4+3*d+2 ∧ p < 8+3*d+1 ∧ 8+3*d+1 ≤ 2*p-2) := by
  dsimp
  omega

/-- Eliminate the last fitted product at p=19. -/
theorem cubic_nineteen (m a b : ZMod 19) (ha : a ≠ 0)
    (fit : -2*a + -2*b = 0) :
    (13-2*m)*a + (4-2*m)*b ≠ 0 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have t : (-2 : ZMod 19) * (a+b) = 0 := by rw [mul_add, fit]
  have eq := (mul_eq_zero.mp t).resolve_left (by decide)
  have hb : b = -a := eq_neg_of_add_eq_zero_right eq
  rw [hb]
  convert mul_ne_zero (show (9 : ZMod 19) ≠ 0 by decide) ha using 1
  ring
end ChargeList
#print axioms ChargeList.cubic_index
#print axioms ChargeList.cubic_nineteen
#print axioms ChargeList.crosses_four
#print axioms ChargeList.in_range
#print axioms ChargeList.double_degree
#print axioms ChargeList.list_bound
