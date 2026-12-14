import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/- Arithmetic part of the list bound, conditional on the first-difference rule. -/
namespace ChargeList
open Finset
variable {p r q : ℕ}
def Exceptional (p r q : ℕ) : Prop :=
  r % 2 = 0 ∧ q % 2 = 0 ∧ r + 4 ≤ q ∧ r+q+1 < p ∧ p ∣ 4*q+r+4

theorem exact_index (hp : p % 2 = 1) (h : Exceptional p r q) :
    2*p = 4*q+r+4 ∧ r%4=2 ∧ p%4=(r/2+2)%4 := by
  obtain ⟨hr,hq,hl,hh,k,hk⟩ := h
  have lt : k < 4 := by
    by_contra! hge
    have := Nat.mul_le_mul_left p hge
    omega
  have md : k%2=0 := by
    have hh' := congrArg (fun a : ℕ => a%2) hk
    rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod] at hh'
    omega
  have two : k = 2 := by
    by_cases hz : k=0
    · rw [hz,mul_zero] at hk
      omega
    omega
  rw [two] at hk
  omega

variable {α : Type*} [NeZero p]

/-- a records the adjacent cycle scalar. b is the even moment table.
Distinct oriented solutions obey the alternative in rule. -/
def Rule (S : Finset α) (r : ℕ) (a : α → ZMod p) (b : α → ℕ → ZMod p)
    (center : ZMod p) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (a i ≠ a j ∧ a i + a j = center) ∨
    (a i = a j ∧ ∃ q, Exceptional p r q ∧ b i q ≠ b j q)

theorem bound (hp : p%2=1) (S : Finset α) (a : α → ZMod p)
    (b : α → ℕ → ZMod p) (center : ZMod p) (rule : Rule S r a b center) :
    S.card ≤ 2*p := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨i,hi⟩ := he
    let t := (2*p-r-4)/4
    let T : Finset (ZMod p) := {a i,center-a i}
    have maps : Set.MapsTo (fun j => (a j,b j t)) (S : Set α)
        (↑(T ×ˢ (univ : Finset (ZMod p)))) := by
      intro j hj
      change (a j,b j t) ∈ T ×ˢ (univ : Finset (ZMod p))
      refine mem_product.mpr ⟨?_,mem_univ _⟩
      by_cases h : a j = a i
      · simp [T,h]
      have hne : j ≠ i := fun eq => h (congrArg a eq)
      have hs := (rule j hj i hi hne).resolve_right (fun he => h he.1)
      have heq := eq_sub_of_add_eq hs.2
      simp [T,heq]
    have inj : Set.InjOn (fun j => (a j,b j t)) (S : Set α) := by
      intro j hj k hk h
      obtain ⟨ha,hb⟩ := Prod.mk.inj h
      by_contra hne
      obtain ⟨_,q,hq,hb'⟩ := (rule j hj k hk hne).resolve_left (fun u => u.1 ha)
      have hq' := (exact_index hp hq).1
      have ht : t=q := by unfold t; omega
      exact hb' (ht ▸ hb : b j q = b k q)
    have hcard : T.card ≤ 2 := by
      simpa using card_insert_le (a i) ({center-a i} : Finset (ZMod p))
    have hc := card_le_card_of_injOn _ maps inj
    rw [card_product,card_univ,ZMod.card] at hc
    exact hc.trans (Nat.mul_le_mul_right p hcard)
  · simp [not_nonempty_iff_eq_empty.mp he]

omit [NeZero p] in
theorem no_exception (S : Finset α) (a : α → ZMod p)
    (b : α → ℕ → ZMod p) (center : ZMod p) (rule : Rule S r a b center)
    (hn : ∀ q, ¬ Exceptional p r q) : S.card ≤ 2 := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨i,hi⟩ := he
    have diff : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → a j ≠ a k ∧ a j+a k=center := by
      intro j hj k hk hne
      exact (rule j hj k hk hne).resolve_right (by
        rintro ⟨_,q,hq,_⟩
        exact hn q hq)
    let T : Finset (ZMod p) := {a i,center-a i}
    have maps : Set.MapsTo a (S : Set α) (T : Set (ZMod p)) := by
      intro j hj
      change a j ∈ T
      by_cases h : j=i
      · simp [h,T]
      simp [T,eq_sub_of_add_eq (diff j hj i hi h).2]
    have inj : Set.InjOn a (S : Set α) := by
      intro j hj k hk h
      by_contra hne
      exact (diff j hj k hk hne).1 h
    exact (card_le_card_of_injOn _ maps inj).trans (by
      simpa using card_insert_le (a i) ({center-a i} : Finset (ZMod p)))
  · simp [not_nonempty_iff_eq_empty.mp he]
end ChargeList
#print axioms ChargeList.exact_index
#print axioms ChargeList.bound
#print axioms ChargeList.no_exception
