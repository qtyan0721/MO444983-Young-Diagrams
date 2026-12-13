import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Linarith

open Finset MvPolynomial
namespace YoungMomentRecovery

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem recover (x : ι → ℚ) (y : κ → ℚ)
    (hc : Fintype.card ι = Fintype.card κ)
    (hm : ∀ j : ℕ, 0 < j → j ≤ Fintype.card ι → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    univ.val.map x = univ.val.map y := by
  have he : ∀ k : ℕ, k ≤ Fintype.card ι →
      aeval x (esymm ι ℚ k) = aeval y (esymm κ ℚ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases h0 : k = 0
      · simp [h0]
      have hn : (k : ℚ) ≠ 0 := by exact_mod_cast h0
      apply mul_left_cancel₀ hn
      have hx := congrArg (aeval x) (mul_esymm_eq_sum ι ℚ k)
      have hy := congrArg (aeval y) (mul_esymm_eq_sum κ ℚ k)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hx hy
      rw [hx,hy]
      congr 1
      refine sum_congr rfl ?_
      intro a ha
      obtain ⟨ha,hl⟩ := mem_filter.mp ha
      have eq := mem_antidiagonal.mp ha
      have hp : aeval x (psum ι ℚ a.2) = aeval y (psum κ ℚ a.2) := by
        simpa only [psum, map_sum, map_pow, aeval_X] using hm a.2 (by omega) (by omega)
      rw [ih a.1 hl (by omega), hp]
  have hprod : ((univ.val.map x).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((univ.val.map y).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, card_val, card_univ, ← hc]
    refine sum_congr rfl ?_
    intro j hj
    have e := he j (by have := mem_range.mp hj; omega)
    rw [aeval_esymm_eq_multiset_esymm, aeval_esymm_eq_multiset_esymm] at e
    rw [e]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hprod

theorem signed_recover (a b : ι → ℚ) (c d : κ → ℚ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, b i < 0)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, d i < 0)
    (hm : ∀ j : ℕ, 0 < j → j ≤ Fintype.card ι + Fintype.card κ →
      (∑ i, a i ^ j) - (∑ i, b i ^ j) = (∑ i, c i ^ j) - (∑ i, d i ^ j)) :
    univ.val.map a = univ.val.map c ∧ univ.val.map b = univ.val.map d := by
  have hh := recover (Sum.elim a d) (Sum.elim b c) rfl (by
    intro j hj hl
    rw [Fintype.card_sum] at hl
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    linarith [hm j hj hl])
  have ee : univ.val.map a + univ.val.map d = univ.val.map b + univ.val.map c := by
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum] at hh
    simpa [Multiset.disjSum,Multiset.map_add,Multiset.map_map,Function.comp_def] using hh
  have e : univ.val.map a = univ.val.map c := by
    have h := congrArg (Multiset.filter (fun x : ℚ => 0 < x)) ee
    simp only [Multiset.filter_add,Multiset.filter_map] at h
    simpa [Function.comp_def,ha,hc,fun i => not_lt.mpr (hb i).le,fun i => not_lt.mpr (hd i).le] using h
  rw [e,add_comm] at ee
  exact ⟨e,(add_right_cancel ee).symm⟩
#print axioms signed_recover
end YoungMomentRecovery
