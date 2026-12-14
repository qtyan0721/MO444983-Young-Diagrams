import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-! Arithmetic obstruction at degree 11 for two small charge vectors.
The derivation of the polynomial and square conditions is supplied separately. -/
namespace Adjacent

variable {p : ℕ} [Fact p.Prime]

private theorem nonsq {a : ZMod p} {k : ℕ} (hk : 2*k=p-1)
    (ha : a ≠ 0) (bad : a^k ≠ 1) (t : ZMod p) (e : t^2=a) : False := by
  have hn : t ≠ 0 := by
    intro h
    subst t
    simp at e
    exact ha e.symm
  exact bad (by rw [← e, ← pow_mul, hk, ZMod.pow_card_sub_one_eq_one hn])

private theorem solveLinear {a b x y : ZMod p} (ha : a ≠ 0)
    (hx : a*x+b=0) (hy : a*y+b=0) : x=y :=
  mul_left_cancel₀ ha (add_right_cancel (hx.trans hy.symm))

/-- The average fourth moment, the next two odd observations and
the square of the difference of the two sums of roots. -/
theorem two_two (hp : 13 ≤ p) (n t : ZMod p)
    (f : 4*n-201=0) (g : n^3-33*n^2+864*n+44496=0)
    (h : t^2=n^2-32*n) : False := by
  have pp : p.Prime := Fact.out
  have R : (8414037 : ZMod p) = 0 := by
    linear_combination (-16*n^2 - 276*n - 27693)*f + 64*g
  have dvd : p ∣ 81 * (109 * 953) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    norm_num
    exact R
  rcases pp.dvd_mul.mp dvd with u | u
  · have := pp.dvd_of_dvd_pow (show p ∣ 3^4 by simpa using u)
    have := Nat.le_of_dvd (by decide : 0 < 3) this
    omega
  rw [sub_eq_add_neg] at f
  rcases pp.dvd_mul.mp u with w|w
  · have := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 109)).mp w
    subst p
    have j : n=23 := solveLinear (by reduce_mod_char; exact of_decide_eq_true rfl) f (by reduce_mod_char)
    rw [j] at h
    apply nonsq (k:=54) (by decide) (by reduce_mod_char; exact of_decide_eq_true rfl) _ t h
    reduce_mod_char
    decide
  · have := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 953)).mp w
    subst p
    have j : n=765 := solveLinear (by reduce_mod_char; exact of_decide_eq_true rfl) f (by reduce_mod_char)
    rw [j] at h
    apply nonsq (k:=476) (by decide) (by reduce_mod_char; exact of_decide_eq_true rfl) _ t h
    reduce_mod_char
    decide

/-- Product of the two quartic discriminants after polynomial reduction. -/
def delta (n : ZMod p) : ZMod p :=
  -20862710362399160120163050765082466944*n^2 +
  403331754721004736095584971606525969024*n +
  10118345867233373117515552650138501045504

theorem one_three (hp : 13 ≤ p) (n t s : ZMod p)
    (f : n^3-57*n^2+2070*n+44496=0)
    (g : n^4-40*n^3+685*n^2+41694*n-804184=0)
    (h : t^2= -n^2+40*n-1443) (d : s^2=delta n) : False := by
  have pp : p.Prime := Fact.out
  have R : (267799481791061536 : ZMod p) = 0 := by
    linear_combination
      (32082313*n^3 - 2908238605*n^2 + 115019373662*n + 2637423166268)*f +
      (-32082313*n^2 + 3453637926*n - 187077460612)*g
  have J : 2053268032*n + 103996549440 = 0 := by
    linear_combination (-416*n^2 + 54632*n + 1222024)*f + (416*n-61704)*g
  have dvd : p ∣ 32*(3457*(179327*13499407)) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    norm_num
    exact R
  rcases pp.dvd_mul.mp dvd with u|u
  · have := pp.dvd_of_dvd_pow (show p ∣ 2^5 by simpa using u)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  rcases pp.dvd_mul.mp u with v|v
  · have := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3457)).mp v
    subst p
    have j : n=2616 := solveLinear (by reduce_mod_char; exact of_decide_eq_true rfl) J (by reduce_mod_char)
    rw [j] at d
    apply nonsq (k:=1728) (by decide) (by unfold delta; reduce_mod_char; exact of_decide_eq_true rfl) _ s d
    unfold delta
    reduce_mod_char
    decide
  rcases pp.dvd_mul.mp v with w|w
  · have := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 179327)).mp w
    subst p
    have j : n=104205 := solveLinear (by reduce_mod_char; exact of_decide_eq_true rfl) J (by reduce_mod_char)
    rw [j] at h
    apply nonsq (k:=89663) (by decide) (by reduce_mod_char; exact of_decide_eq_true rfl) _ t h
    reduce_mod_char
    decide
  · have := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 13499407)).mp w
    subst p
    have j : n=2461560 := solveLinear (by reduce_mod_char; exact of_decide_eq_true rfl) J (by reduce_mod_char)
    rw [j] at d
    apply nonsq (k:=6749703) (by decide) (by unfold delta; reduce_mod_char; exact of_decide_eq_true rfl) _ s d
    unfold delta
    reduce_mod_char
    decide
end Adjacent
