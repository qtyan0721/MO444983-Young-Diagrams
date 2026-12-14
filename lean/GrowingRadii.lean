import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite steps in the quantitative argument for growing radius counts.
Inputs from interpolation, the coefficient identities and the size estimates
are assumptions. No formal proof of reconstruction is asserted here.
-/
namespace GrowingRadii

/-- The index of the largest monomial and the count of crossed nodes
are both monotone. Some adjacent grid endpoints have identical data. -/
theorem quiet_interval (m c : ℕ → ℕ) (d L : ℕ) (hm : Monotone m)
    (hc : Monotone c) (hd : ∀ i, m i ≤ d) (hl : ∀ i, c i ≤ L) :
    ∃ i ≤ d+L, m i = m (i+1) ∧ c i = c (i+1) := by
  by_contra h
  have aux (i : ℕ) (hi : i ≤ d+L+1) : i ≤ m i + c i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have hh : ¬(m i = m (i+1) ∧ c i = c (i+1)) := fun he => h ⟨i,by omega,he⟩
      have ha := hm (show i ≤ i+1 by omega)
      have hb := hc (show i ≤ i+1 by omega)
      have := ih (by omega)
      omega
  have := aux (d+L+1) le_rfl
  have := hd (d+L+1)
  have := hl (d+L+1)
  omega

/-- Size ratio across one half of a quiet interval. -/
theorem damp {a u B : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 1 < B)
    (hk : 1 ≤ k) (he : a * B^k ≤ u) : a * B ≤ u := by
  have h : B ≤ B^k := by
    simpa using (pow_le_pow_right₀ hb.le hk)
  exact (mul_le_mul_of_nonneg_left h ha).trans he

/-- Row combination before taking any limits. -/
theorem residual (h p w t g f v j : ℝ) :
    t * (h*w-2*j*(p*g+h*f)) =
    h*(w*t-2*j*(p*v+t*f)) + 2*j*p*(h*v-t*g) := by ring

/-- A nonzero signed half-integer sum cannot have magnitude below 1/2. -/
theorem cluster_zero {z a c : ℝ} (hz : z=0 ∨ 1 ≤ 2*|z|)
    (he : z=a*c) (hs : 2*|a| *|c| < 1) : z=0 := by
  rcases hz with h|h
  · exact h
  rw [he, abs_mul, ← mul_assoc] at h
  exact False.elim ((not_lt.mpr h) hs)

/-- On each plateau, 2 x times the derivative of sqrt(x) times a
constant is its value. The factors below use x=r^2. -/
theorem plateau {r v u : ℝ} (he : 2*r*u=v) : 2*r^2*u = r*v := by
  linear_combination r*he

/-- Error propagation in the nearly alternating ratio. -/
theorem step_error {h g ε : ℝ} (he : |h+g| ≤ ε) :
    |g| ≤ |h|+ε := by
  calc
    |g| = |(h+g)-h| := by ring_nf
    _ ≤ |h+g| + |h| := abs_sub _ _
    _ ≤ |h| + ε := by linarith

theorem alternating_bound (u : ℕ → ℝ) (ε : ℝ)
    (he : ∀ i, |u i + u (i+1)| ≤ ε)
    (b : ℕ) (hb : |u b| ≤ ε) (j : ℕ) :
    |u (b+j)| ≤ (j+1:ℝ)*ε := by
  induction j with
  | zero => simpa using hb
  | succ j ih =>
    rw [← Nat.add_assoc]
    have h := step_error (he (b+j))
    push_cast
    linarith

/-- At the maximum small-node moment, the other convolution entries
are controlled by the off-diagonal mass. -/
theorem dominant {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι)
    (a v : ι → ℝ) {M E η : ℝ}
    (hm : m ∈ s) (hx : |a m| = 1) (hM : |v m| = M)
    (hv : ∀ i ∈ s, |v i| ≤ M)
    (ha : ∑ i ∈ s.erase m, |a i| ≤ η)
    (he : |∑ i ∈ s, a i*v i| ≤ E) : M ≤ E+η*M := by
  have hM0 : 0 ≤ M := hM ▸ abs_nonneg (v m)
  have hsmall : |∑ i ∈ s.erase m, a i*v i| ≤ η*M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s.erase m, |a i| *M := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv i (Finset.mem_of_mem_erase hi)) (abs_nonneg _)
      _ ≤ η*M := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha hM0
  rw [← Finset.sum_erase_add _ _ hm] at he
  have h := step_error he
  rw [abs_mul,hx,one_mul,hM] at h
  linarith

theorem absorb {M C η : ℝ} (hm : 0 ≤ M) (hh : η ≤ 1/2)
    (he : M ≤ C+η*M) : M ≤ 2*C := by nlinarith

/-- Exponent accounting for the plateau and the grid. -/
theorem scales (u L : ℝ) :
    (u^2*L^4)*L^2 = u^2*L^6 ∧
    (u*L^2)*L^2 = u*L^4 := by constructor <;> ring

end GrowingRadii
