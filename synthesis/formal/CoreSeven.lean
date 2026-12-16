import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 4000000
namespace Seven
open Polynomial

theorem uniqueness {K : Type*} [Field K] (A B C D H : K[X]) (d : ℕ)
    (ha : A.natDegree ≤ d) (hb : B.natDegree ≤ d)
    (hc : C.natDegree ≤ d) (hd : D.natDegree ≤ d)
    (h : X^(2*d+1) ∣ A-H*B) (k : X^(2*d+1) ∣ C-H*D) :
    A*D = C*B := by
  have v : X^(2*d+1) ∣ A*D-C*B := by
    rw [show A*D-C*B = (A-H*B)*D - (C-H*D)*B by ring]
    exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left k _)
  by_contra hh
  have u := natDegree_le_of_dvd v (sub_ne_zero.mpr hh)
  rw [natDegree_X_pow] at u
  have m := natDegree_sub_le (A*D) (C*B)
  have j := natDegree_mul_le (p := A) (q := D)
  have l := natDegree_mul_le (p := C) (q := B)
  omega

def F {R : Type*} [CommRing R] (y : R) :=
  y*(y^2-1)*(y^2-9)*(y^2-25)

theorem step (y : ℤ) : 315 ∣ F y := by
  have t5 : 5 ∣ F y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have h : ∀ x : ZMod 5, F x = 0 := by decide +kernel
    unfold F at *
    push_cast
    exact h _
  have t7 : 7 ∣ F y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have h : ∀ x : ZMod 7, F x = 0 := by decide +kernel
    unfold F at *
    push_cast
    exact h _
  have t9 : 9 ∣ F y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have h : ∀ x : ZMod 9, F x = 0 := by decide +kernel
    unfold F at *
    push_cast
    exact h _
  omega

theorem sums (l : List ℤ) : 315 ∣
    (l.map (fun x => x^7)).sum - 35*(l.map (fun x => x^5)).sum +
    259*(l.map (fun x => x^3)).sum - 225*l.sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons,List.sum_cons]
    have a := dvd_add (step y) ih
    unfold F at a
    ring_nf at a ⊢
    exact a

theorem low (l : List ℤ) (z : ℤ) (h : l.sum = 0)
    (h3 : (l.map (fun x => x^3)).sum = 0)
    (h5 : (l.map (fun x => x^5)).sum = 0)
    (h7 : (l.map (fun x => x^7)).sum = 2^7*14*z) : 45 ∣ z := by
  have t := sums l
  rw [h,h3,h5,h7] at t
  norm_num at t
  omega

theorem tooBig (x : ℕ) (h : 25133224577015779496415 ≤ x) (u : x ≤ 12400000000000000000000) : False := by omega

theorem sieve (z : ℤ) (h0 : 45 ∣ z)
    (h11 : 11 ∣ z)
    (h13 : 13 ∣ z)
    (h17 : 17 ∣ z)
    (h19 : 19 ∣ z)
    (h23 : 23 ∣ z)
    (h29 : 29 ∣ z)
    (h31 : 31 ∣ z)
    (h37 : 37 ∣ z)
    (h41 : 41 ∣ z)
    (h43 : 43 ∣ z)
    (h47 : 47 ∣ z)
    (h53 : 53 ∣ z)
    (h59 : 59 ∣ z)
    (h61 : 61 ∣ z)
    (bound : z.natAbs ≤ 12400000000000000000000) : z = 0 := by
  have c11 : IsCoprime (45:ℤ) 11 := ⟨1,-4,by norm_num⟩
  have g11 : 495 ∣ z := c11.mul_dvd h0 h11
  have c13 : IsCoprime (495:ℤ) 13 := ⟨1,-38,by norm_num⟩
  have g13 : 6435 ∣ z := c13.mul_dvd g11 h13
  have c17 : IsCoprime (6435:ℤ) 17 := ⟨2,-757,by norm_num⟩
  have g17 : 109395 ∣ z := c17.mul_dvd g13 h17
  have c19 : IsCoprime (109395:ℤ) 19 := ⟨8,-46061,by norm_num⟩
  have g19 : 2078505 ∣ z := c19.mul_dvd g17 h19
  have c23 : IsCoprime (2078505:ℤ) 23 := ⟨9,-813328,by norm_num⟩
  have g23 : 47805615 ∣ z := c23.mul_dvd g19 h23
  have c29 : IsCoprime (47805615:ℤ) 29 := ⟨27,-44508676,by norm_num⟩
  have g29 : 1386362835 ∣ z := c29.mul_dvd g23 h29
  have c31 : IsCoprime (1386362835:ℤ) 31 := ⟨22,-983870399,by norm_num⟩
  have g31 : 42977247885 ∣ z := c31.mul_dvd g29 h31
  have c37 : IsCoprime (42977247885:ℤ) 37 := ⟨15,-17423208602,by norm_num⟩
  have g37 : 1590158171745 ∣ z := c37.mul_dvd g31 h37
  have c41 : IsCoprime (1590158171745:ℤ) 41 := ⟨19,-736902567394,by norm_num⟩
  have g41 : 65196485041545 ∣ z := c41.mul_dvd g37 h41
  have c43 : IsCoprime (65196485041545:ℤ) 43 := ⟨9,-13645775938928,by norm_num⟩
  have g43 : 2803448856786435 ∣ z := c43.mul_dvd g41 h43
  have c47 : IsCoprime (2803448856786435:ℤ) 47 := ⟨44,-2624505312736237,by norm_num⟩
  have g47 : 131762096268962445 ∣ z := c47.mul_dvd g43 h47
  have c53 : IsCoprime (131762096268962445:ℤ) 53 := ⟨27,-67124086778528038,by norm_num⟩
  have g53 : 6983391102255009585 ∣ z := c53.mul_dvd g47 h53
  have c59 : IsCoprime (6983391102255009585:ℤ) 59 := ⟨58,-6865028541199839931,by norm_num⟩
  have g59 : 412020075033045565515 ∣ z := c59.mul_dvd g53 h59
  have c61 : IsCoprime (412020075033045565515:ℤ) 61 := ⟨6,-40526564757348744149,by norm_num⟩
  have g61 : 25133224577015779496415 ∣ z := c61.mul_dvd g59 h61
  by_contra hn
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr g61)
  norm_num at this
  exact tooBig _ this bound

theorem four_changes (m3 m4 m5 m6 h a b c : ℚ)
    (h3 : m3 < 0)
    (u : 0 < m5-a*m4+b*m3) (v : 0 < m6-a*m5+b*m4-c*m3)
    (k : m4 = h*m3) :
    m5/m3 < a*h-b ∧ m6/m3 < a*(m5/m3)-b*h+c := by
  constructor
  · rw [div_lt_iff_of_neg h3]
    rw [k] at u
    linarith
  · rw [div_lt_iff_of_neg h3, add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_lt h3)]
    rw [k] at v
    linarith

#print axioms uniqueness
#print axioms step
#print axioms sums
#print axioms low
#print axioms sieve
#print axioms four_changes
end Seven
