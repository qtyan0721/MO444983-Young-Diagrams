import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
MO 444983. List bounds for the normalized candidate set. The inputs
are the two coefficient equations at a first unequal even coordinate.
Their derivation and the reduction to these indices are on paper.
-/
namespace CoreList
variable {p r q : ℕ}

def Exceptional (p r q : ℕ) : Prop :=
  r+4 ≤ q ∧ q % 2 = 0 ∧ r+q+1 < p ∧ 4*q+r+4 = 2*p

theorem only_twice (hp : p%2 = 1) (hr : 2 ≤ r) (er : r%2=0)
    (hlt : r+q+1 < p) (h : p ∣ 4*q+r+4) : 4*q+r+4 = 2*p := by
  obtain ⟨k,e⟩ := h
  have b : k < 4 := by
    by_contra! he
    have := Nat.mul_le_mul_left p he
    omega
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with u|u|u|u <;> rw [u] at e <;> omega

theorem exceptional_range [Fact p.Prime] (hp : p%2=1) (hr : 2 ≤ r) (h : Exceptional p r q) :
    r%4=2 ∧ 5*r+20 ≤ 2*p ∧ 19 ≤ p ∧ (r=2 → p%4=3) := by
  unfold Exceptional at h
  have h15 : p ≠ 15 := by
    intro h
    have e : p.Prime := Fact.out
    rw [h] at e
    exact (by decide : ¬ Nat.Prime 15) e
  omega

variable {α : Type} [Fact p.Prime]

/-- Candidate parameters are single-cycle central characters.
Coordinates are indexed by cycle length after orientation. -/
structure Data (α : Type) (p r : ℕ) [Fact p.Prime] where
  c : α → ℕ → ZMod p
  x : ZMod p
  nz : x ≠ 0
  hp : p%2=1
  hr : 2 ≤ r
  er : r%2=0
  pair : ∀ a b, a ≠ b → ∃ q : ℕ,
    r < q ∧ q%2=0 ∧ r+q+1 < p ∧
    (∀ j, r < j → j < q → c a j = c b j) ∧ c a q ≠ c b q ∧
    (if q=r+2 then (q:ZMod p)*(c a q ^ 2-c b q ^ 2) else 0) =
      (r:ZMod p)^2*q*(4*q+r+4)*x*(c a q-c b q)

namespace Data
variable (D : Data α p r)
def centerSum : ZMod p := (r:ZMod p)^2*(4*((r:ZMod p)+2)+r+4)*D.x

theorem alternatives (a b : α) (hne : a ≠ b) :
    (D.c a (r+2) ≠ D.c b (r+2) ∧ D.c a (r+2)+D.c b (r+2)=D.centerSum) ∨
    (D.c a (r+2) = D.c b (r+2) ∧ ∃ q, Exceptional p r q ∧ D.c a q ≠ D.c b q) := by
  obtain ⟨q,lt,eq,hi,early,diff,test⟩ := D.pair a b hne
  have hr := D.hr
  have er := D.er
  have nq : (q:ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by omega : 0<q) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have nr : (r:ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by omega : 0<r) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have nd := sub_ne_zero.mpr diff
  by_cases e : q=r+2
  · rw [if_pos e] at test
    left
    rw [← e]
    refine ⟨diff,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero nq nd)
    have ce : D.centerSum = (r:ZMod p)^2*(4*q+r+4)*D.x := by
      simp [centerSum,e]
    rw [ce]
    linear_combination test
  · rw [if_neg e] at test
    right
    refine ⟨early _ (by omega) (by omega),q,⟨by omega,eq,hi,?_⟩,diff⟩
    apply only_twice D.hp hr er hi
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    by_contra h
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 nr) nq) h) D.nz) nd) test.symm

def bit (a : α) : Bool := decide ((D.c a (r+2)).val ≤ (D.centerSum-D.c a (r+2)).val)

theorem equal_of_bit {a b : α} (he : D.bit a = D.bit b) :
    D.c a (r+2) = D.c b (r+2) := by
  by_cases h : a=b
  · rw [h]
  rcases D.alternatives a b h with ⟨_,s⟩|s
  · unfold bit at he
    rw [← s, add_sub_cancel_left, add_sub_cancel_right] at he
    have k : (D.c a (r+2)).val ≤ (D.c b (r+2)).val ↔
        (D.c b (r+2)).val ≤ (D.c a (r+2)).val := by simpa using he
    apply ZMod.val_injective
    omega
  · exact s.1

def slot (p r : ℕ) := (2*p-(r+4))/4

theorem encode_injective :
    Function.Injective (fun a => (D.bit a,D.c a (slot p r))) := by
  intro a b e
  have hb := D.equal_of_bit (congrArg Prod.fst e)
  have hs : D.c a (slot p r) = D.c b (slot p r) := congrArg Prod.snd e
  by_contra hn
  rcases D.alternatives a b hn with h|⟨_,q,h,ne⟩
  · exact h.1 hb
  unfold Exceptional at h
  rw [show slot p r = q by unfold slot; omega] at hs
  exact ne hs

include D in
theorem bound [Fintype α] : Fintype.card α ≤ 2*p := by
  simpa only [Fintype.card_prod,Fintype.card_bool,ZMod.card] using
    Fintype.card_le_of_injective _ D.encode_injective

theorem bit_injective (no : ∀ q, ¬Exceptional p r q) : Function.Injective D.bit := by
  intro a b e
  by_contra h
  rcases D.alternatives a b h with s|⟨_,q,u,_⟩
  · exact s.1 (D.equal_of_bit e)
  · exact no q u

include D in
theorem binary [Fintype α]
    (h : p < 19 ∨ r%4 ≠ 2 ∨ 2*p < 5*r+20 ∨ (r=2 ∧ p%4=1)) :
    Fintype.card α ≤ 2 := by
  have no : ∀ q, ¬Exceptional p r q := by
    intro q he
    have := exceptional_range D.hp D.hr he
    omega
  simpa using Fintype.card_le_of_injective _ (D.bit_injective no)

include D in
theorem singleton (h : p ≤ 2*r+3) : Subsingleton α := by
  constructor
  intro a b
  by_contra ne
  obtain ⟨q,u,v,w,_⟩ := D.pair a b ne
  have := D.er
  omega
end Data
end CoreList
