import CoreList
import Mathlib.Tactic.Linarith

/-! Additional elimination, support and prefix bounds. -/
namespace CoreList

/-- Sum of the four loss-two terms, after clearing 4 and using the
degree m+1 equation. The support counts are external to this lemma. -/
theorem loss_two {R : Type} [CommRing R] (r q : R) :
    -2*(r+q)*(r+q+1)*r*q
    - r*q*(r*q+r*(r+q+2))
    + 2*q*(q+1)*r*(q-r)
    + r*q*r*(r-2) =
    -2*q*r^2*(4*q+r+4) := by ring

/-- An exceptional slot cannot occur in a small Durfee square.
The Newton argument furnishing the support bound is on paper. -/
theorem size_obstruction {p r q d e m : ℕ}
    (ex : Exceptional p r q) (support : q ≤ d+e)
    (hd : d*d ≤ m) (he : e*e ≤ m) : p*p ≤ 25*m := by
  unfold Exceptional at ex
  have hi : 2*p ≤ 5*(d+e) := by omega
  have a := Nat.mul_le_mul hi hi
  have u : 2*d*e ≤ d*d+e*e := by
    have h : (2:ℤ)*d*e ≤ (d:ℤ)*d+e*e := by nlinarith [sq_nonneg ((d:ℤ)-e)]
    exact_mod_cast h
  nlinarith

variable {α : Type} {p r : ℕ} [Fact p.Prime]
namespace Data
variable (D : Data α p r)

theorem binary_of_small_slots {m : ℕ} [Fintype α]
    (area : 25*m < p*p) (d : α → ℕ) (hd : ∀ a, d a * d a ≤ m)
    (support : ∀ a b q, Exceptional p r q → D.c a (r+2) = D.c b (r+2) →
      D.c a q ≠ D.c b q → q ≤ d a + d b) : Fintype.card α ≤ 2 := by
  have hi : Function.Injective D.bit := by
    intro a b hb
    have eq := D.equal_of_bit hb
    by_contra h
    rcases D.alternatives a b h with u|⟨_,q,ex,ne⟩
    · exact u.1 eq
    exact (not_le.mpr area) (size_obstruction ex (support _ _ _ ex eq ne) (hd a) (hd b))
  simpa using Fintype.card_le_of_injective _ hi

theorem single_of_center (a : α) (h : D.c a (r+2)+D.c a (r+2)=D.centerSum)
    (no : ∀ q, ¬Exceptional p r q) : Subsingleton α := by
  have one (b : α) : a=b := by
    by_contra hn
    rcases D.alternatives a b hn with ⟨ne,eq⟩|⟨_,q,u,_⟩
    · exact ne (add_left_cancel (h.trans eq.symm))
    · exact no q u
  exact ⟨fun b c => (one b).symm.trans (one c)⟩

end Data

theorem unary_order {p t u A : ℕ} (ht : t < p) (hu : u*p ≤ A) (hp : 3 ≤ p) :
    t*u ≤ 2*A-2 := by
  
  by_cases h : u=0
  · simp [h]
  have := Nat.mul_le_mul_right p (show 1 ≤ u by omega)
  have h' : t*u ≤ A := by rw [mul_comm];exact le_trans (Nat.mul_le_mul_left u ht.le) hu
  omega

/-- Maximum degree needed when the two leading even digit orders
are at most A-1. -/
theorem pair_order {i j A : ℕ} (hi : i<A) (hj : j<A) :
    i+j+(if i=j then 0 else 1) ≤ 2*A-2 := by
  split <;> omega
end CoreList
