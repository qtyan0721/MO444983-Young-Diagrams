import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- An algebraic replacement for the Rolle step of GrowingRadii §5.
   The finite set indexes terms, so repeated bases are allowed. -/
namespace WindowAudit
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem witness (S : Finset ι) (x w : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) :
    ∃ j ≤ S.card, (∑ i ∈ S, w i * (-x i)^j) ≤ 0 := by
  induction S using Finset.induction_on generalizing w with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a S ha ih =>
    have xa := hx a (mem_insert_self _ _)
    obtain ⟨j, hj, h⟩ := ih (fun i => w i * (x a - x i))
      (fun i hi => hx i (mem_insert_of_mem hi))
    by_contra! bad
    rw [card_insert_of_notMem ha] at bad
    have lo := bad j (by omega)
    have hi := bad (j+1) (by omega)
    rw [sum_insert ha] at lo hi
    have e : (∑ i ∈ S, w i * (x a - x i) * (-x i)^j) =
        (∑ i ∈ S, w i * (-x i)^(j+1)) + x a * (∑ i ∈ S, w i * (-x i)^j) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [e] at h
    rw [pow_succ] at hi
    linarith only [h, hi, mul_nonneg xa lo.le]

lemma walk (v : ℕ → ℝ) (L : ℕ) (ε : ℝ)
    (step : ∀ j < L, |v (j+1) - v j| ≤ ε)
    (i j : ℕ) (h : i ≤ j) (hj : j ≤ L) :
    |v j - v i| ≤ ((j:ℝ) - i) * ε := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hs := step j hj
    have hi := ih (by omega)
    rw [abs_le] at hs hi ⊢
    push_cast
    constructor <;> linarith

theorem window (S : Finset ι) (x w : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i)
    (H G : ℕ → ℝ) (hp : ∀ j ≤ S.card, 0 < H j)
    (mom : ∀ j ≤ S.card, G j = ∑ i ∈ S, w i * (x i)^j)
    (ε : ℝ) (he : 0 ≤ ε)
    (step : ∀ j < S.card, |G (j+1)/H (j+1) + G j/H j| ≤ ε) :
    ∀ j ≤ S.card, |G j/H j| ≤ (S.card:ℝ) * ε := by
  let v (j : ℕ) := (-1:ℝ)^j * (G j/H j)
  have e (j : ℕ) (hj : j ≤ S.card) :
      v j * H j = ∑ i ∈ S, w i * (-x i)^j := by
    unfold v
    rw [mul_assoc, div_mul_cancel₀ _ (hp j hj).ne', mom j hj, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← neg_one_mul (x i), mul_pow]
    ring
  have st (i : ℕ) (hi : i < S.card) : |v (i+1)-v i| ≤ ε := by
    have id : v (i+1)-v i = -((-1:ℝ)^i * (G (i+1)/H (i+1) + G i/H i)) := by
      unfold v
      rw [pow_succ]
      ring
    rw [id, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact step i hi
  obtain ⟨a,ha,hlo⟩ := witness S x w hx
  obtain ⟨b,hb,hhi⟩ := witness S x (fun i => -w i) hx
  simp only [neg_mul, sum_neg_distrib] at hhi
  rw [← e a ha] at hlo
  rw [← e b hb] at hhi
  have lo : v a ≤ 0 := le_of_mul_le_mul_right (by simpa using hlo : v a * H a ≤ 0 * H a) (hp a ha)
  have hi : 0 ≤ v b := le_of_mul_le_mul_right (by simpa using hhi : 0 * H b ≤ v b * H b) (hp b hb)
  have close (j k : ℕ) (hj : j ≤ S.card) (hk : k ≤ S.card) :
      v j - v k ≤ (S.card:ℝ) * ε := by
    have aux (u t : ℕ) (hut : u ≤ t) (ht : t ≤ S.card) :
        |v t-v u| ≤ (S.card:ℝ)*ε := by
      refine (walk v S.card ε st u t hut ht).trans (mul_le_mul_of_nonneg_right ?_ he)
      exact (sub_le_self _ (Nat.cast_nonneg u)).trans (Nat.cast_le.mpr ht)
    rcases Nat.le_total k j with h|h
    · exact (le_abs_self _).trans (aux k j h hj)
    · exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact aux j k h hk)
  intro j hj
  have ev : |v j| = |G j/H j| := by simp [v, abs_mul, abs_pow]
  rw [← ev, abs_le]
  constructor <;> linarith only [lo, hi, close j a hj ha, close b j hb hj]

/-- Counts needed for the asymmetric cutoffs and Hermite interpolation. -/
theorem budget (L M : ℕ) (hl : 2 ≤ L) (hm : L ≤ M)
    (hu : 2*M ≤ L*(L+1)) :
    let d := 2*L
    let N := 2*M+3*L
    let J := N+2*M-1
    (N-1-d)-(L-1) = 2*M ∧ 4*L ≤ J ∧ N+d-2 ≤ J ∧ N+L ≤ J ∧
      d+L ≤ J ∧ N+2*M-1 = J ∧ 4*J+2 = 16*M+12*L-2 ∧
      4*J+2 ≤ 8*L^2+20*L-2 ∧ 8*L^2+20*L-2 ≤ 32*L^2+2 := by
  have hsq : L ≤ L^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right L (by omega)
  rw [Nat.mul_add, Nat.mul_one, ← pow_two] at hu
  dsimp
  omega

#print axioms witness
#print axioms window
#print axioms budget
end WindowAudit
