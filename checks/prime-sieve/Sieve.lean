import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CoreSieve
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- The Frobenius power of a periodic filter is its augmentation to that power. -/
theorem periodic_filter {R : Type*} [CommRing R] [CharP R p] (x : R) (hx : x^p=1)
    (f : Fin p → R) :
    (∑ i, f i * x ^ i.val)^p = (∑ i, f i)^p := by
  rw [sum_pow_char, sum_pow_char]
  apply sum_congr rfl
  intro i _
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow, mul_one]

theorem filter_injective {R : Type*} [CommRing R] [CharP R p] (x : R) (hx : x^p=1)
    (f : Fin p → R) (hu : IsUnit (∑ i, f i)) (v : R)
    (he : (∑ i, f i * x ^ i.val) * v = 0) : v = 0 := by
  have h : (∑ i, f i * x ^ i.val)^p * v = 0 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    generalize ∑ i, f i * x ^ i.val = a at *
    rw [show a^p = a^(m+1) by rw [hm], pow_succ, mul_assoc, he, mul_zero]
  rw [periodic_filter x hx f] at h
  exact (hu.pow p).mul_right_eq_zero.mp h

variable {K : Type*} [Field K]

/-- The p+1 fitted coefficient after reducing H=p. -/
theorem boundary (r j a c : K) (hh : r+j+1=0)
    (h : a + 2*(r+j+1)*c = -(r*(4*j+r+4))/2) :
    a = 3*r^2/2 := by
  rw [hh, mul_zero, zero_mul, add_zero] at h
  rw [h]
  congr 1
  linear_combination -4*r*hh

/-- Affine last observation, with a shared change u in the two reconstructions. -/
theorem last_coordinate (a b x y u v w : K) (h2 : (2:K) ≠ 0) (hab : a ≠ b)
    (hx : -2*b*(x+u)+v = -2*a*x+w)
    (hy : -2*b*(y+u)+v = -2*a*y+w) : x=y := by
  have h : 2*(a-b)*(x-y)=0 := by linear_combination hx - hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero h2 (sub_ne_zero.mpr hab)))

/-- Count bad fibres after forgetting the final moment. -/
theorem graph_bound {K : Type*} {A B : Type*} [DecidableEq B] (S : Finset A) (lo : A → B)
    (last : A → K) (inj : Set.InjOn (fun i => (lo i,last i)) (S : Set A))
    (h : ∀ i ∈ S, ∀ j ∈ S, lo i = lo j → last i = last j) :
    S.card ≤ (S.image lo).card := by
  apply card_le_card_of_injOn lo (fun i hi => mem_image_of_mem lo hi)
  intro i hi j hj eq
  exact inj hi hj (Prod.ext eq (h i hi j hj eq))

/-- Parameter constraints for the sieve with exponents in units of log T. -/
theorem exponents (e : ℚ) (he : 0 < e) :
    let a := 3+2*e
    let b := 1+e
    1+b < 2*b ∧ 2+b < a ∧ 6*a+5+2*b=25+14*e := by
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  · ring
end CoreSieve
#print axioms CoreSieve.periodic_filter
#print axioms CoreSieve.filter_injective
#print axioms CoreSieve.boundary
#print axioms CoreSieve.last_coordinate
#print axioms CoreSieve.graph_bound
#print axioms CoreSieve.exponents

namespace CoreSieve
variable {K : Type*} [Field K]

/-- Eliminate the induced change at j using the previous mixed equation. -/
theorem mixed_separation (x y a b d u : K) (h : a ≠ b) (hd : d ≠ 0)
    (h1 : d*(x-y)+u=0) (h2 : a*(d*(x-y))+b*u=0) : x=y := by
  have hz : (a-b)*(d*(x-y))=0 := by linear_combination h2 - b*h1
  have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left hd)

theorem slope_identity (q r t j : K) (h : q+t = r+j) :
    r*(4*j+r+4)-q*(4*t+q+4) = (q-r)*(3*(q+r)-4*(q+t)-4) := by
  linear_combination -4*r*h

/-- If the old prefix and a label determine the vector, count all bad vectors. -/
theorem encoded_bound {A B C : Type*} [DecidableEq B] [DecidableEq C]
    (S : Finset A) (low : A → B) (label : A → C)
    (U : Finset B) (V : Finset C) (hp : ∀ i ∈ S, low i ∈ U)
    (hl : ∀ i ∈ S, label i ∈ V)
    (hi : ∀ i ∈ S, ∀ j ∈ S, low i = low j → label i = label j → i=j) :
    S.card ≤ U.card * V.card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun i => (low i, label i)) ?_ ?_
  · intro i h
    exact Finset.mem_product.mpr ⟨hp i h, hl i h⟩
  · intro i h j g eq
    exact hi i h j g (congrArg Prod.fst eq) (congrArg Prod.snd eq)
end CoreSieve
#print axioms CoreSieve.mixed_separation
#print axioms CoreSieve.slope_identity
#print axioms CoreSieve.encoded_bound
