import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Algebraic last step of the odd-prime lifting argument. We isolate exactly
the hypotheses on the two sequences, including the first nonzero
coefficients. The exterior-power calculation yielding those hypotheses
is on paper in the accompanying research note.
-/
namespace ChargeSeparation

variable {p : ℕ} [Fact p.Prime]
abbrev Series (p : ℕ) := ℕ → ZMod p
def Starts (s : Series p) (n : ℕ) : Prop :=
  (∀ k < n, s k = 0) ∧ s n ≠ 0

lemma unique_start {s t : Series p} {a b : ℕ}
    (hs : Starts s a) (ht : Starts t b) (cancel : ∀ n, s n + t n = 0) :
    a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (hs.2 (by simpa [ht.1 a h] using cancel a)).elim
  · exact h
  · exact (ht.2 (by simpa [hs.1 b h] using cancel b)).elim

def index (i j : ℕ) := i + j + if i = j then 0 else 1

omit [Fact p.Prime] in
lemma separated {i j H : ℕ} (odd : H % 2 = 1) (ph : p ∣ H)
    (pi : p ∣ i + 1) (pj : ¬p ∣ j) : H ≠ index i j := by
  intro h
  unfold index at h
  split at h
  · omega
  · have e : H = (i+1)+j := by omega
    rw [e] at ph
    exact pj ((Nat.dvd_add_right pi).mp ph)

/-- In both the unlifted and lifted cases, the next coefficient w is
congruent to the negative of the leading shift. -/
def Mixed (p i j : ℕ) : ZMod p :=
  if i = j then (i : ZMod p) else -(i : ZMod p)*j + -(j : ZMod p)*i

lemma mixed_nonzero (hp : 2 < p) {i j : ℕ}
    (hi : p ∣ i+1) (hj : ¬p ∣ j) : Mixed p i j ≠ 0 := by
  have ni : (i : ZMod p) ≠ 0 := by
    intro e
    have z := (ZMod.natCast_eq_zero_iff (i+1) p).mpr hi
    rw [Nat.cast_add,Nat.cast_one,e,zero_add] at z
    exact one_ne_zero z
  have nj : (j : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff j p).mp hj
  have two : (2 : ZMod p) ≠ 0 := by
    have n : ¬p ∣ 2 := fun h => (not_le.mpr hp) (Nat.le_of_dvd (by decide) h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp n
  unfold Mixed
  split
  · exact ni
  · rw [show -(i : ZMod p)*j + -(j : ZMod p)*i = -(2*i*j) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two ni) nj)

/-- If both changes are genuine, the antisymmetric and mixed
discrepancies cannot cancel at every index. -/
theorem no_cancellation (hp : 2 < p) {i j H : ℕ} {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (odd : H % 2 = 1) (ph : p ∣ H) (pi : p ∣ i + 1) (pj : ¬p ∣ j)
    {s t : Series p} (hs : Starts s H)
    (low : ∀ k < index i j, t k = 0)
    (top : 2*t (index i j) = a*b*Mixed p i j) :
    ¬ (∀ n, s n + t n = 0) := by
  intro cancel
  apply separated odd ph pi pj
  apply unique_start hs _ cancel
  refine ⟨low,?_⟩
  intro h
  rw [h,mul_zero] at top
  exact mul_ne_zero (mul_ne_zero ha hb) (mixed_nonzero hp pi pj) top.symm

omit [Fact p.Prime] in
/-- The only possible collisions at an equal core area in the first digit
are below p, provided the obstruction at p has been ruled out separately. -/
theorem small_collision {i j H : ℕ} (ph : p ∣ H ∨ H < p)
    (odd : H % 2 = 1) (pi : p ∣ i+1 ∨ i < p) (pj : p ∣ j+1 ∨ j < p)
    (ni : ¬ p ∣ i) (nj : ¬ p ∣ j) (ne : H ≠ p)
    (eq : H = index i j) : H < p := by
  rcases ph with h|h
  · rcases pi with hi|hi
    · exact (separated odd h hi nj eq).elim
    rcases pj with hj|hj
    · apply False.elim
      apply separated odd h hj ni
      rw [eq]
      unfold index
      by_cases h0 : i=j
      · subst j; rfl
      · simp [h0,Ne.symm h0,add_comm]
    have bound : H < 2*p := by unfold index at eq; split at eq <;> omega
    obtain ⟨k,hk⟩ := h
    rcases show k=0 ∨ k=1 ∨ 2 ≤ k by omega with a|a|a
    · rw [hk,a] at odd; simp at odd
    · rw [a,mul_one] at hk; contradiction
    · have := Nat.mul_le_mul_right p a
      rw [mul_comm k p] at this
      omega
  · exact h
end ChargeSeparation
