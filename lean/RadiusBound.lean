import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Algebraic steps in the fixed-radius obstruction for MO 444983.
The extraction of the limits and the exponential-polynomial argument are external.
-/
namespace RadiusBound

section
variable {R : Type*} [CommRing R]

/-- w is the normalized diagonal difference at 4j.
The odd row and its double supply h*d = t*g. -/
theorem combine {j w t h hprev d g gprev : R}
    (hc : h*d = t*g)
    (he : w*t = 2*j*(hprev*d + t*gprev)) :
    t * (h*(w - 2*j*gprev) - 2*j*hprev*g) = 0 := by
  linear_combination h*he + 2*j*hprev*hc

theorem scaled [IsDomain R] {j w t h hprev d g gprev : R}
    (hc : h*d = t*g)
    (he : w*t = 2*j*(hprev*d + t*gprev))
    (ht : t ≠ 0) :
    h*(w - 2*j*gprev) = 2*j*hprev*g :=
  sub_eq_zero.mp ((mul_eq_zero.mp (combine hc he)).resolve_left ht)

end

/-- The two rows at j and twice that odd index, followed by the 4j row. -/
theorem diagonal {j h p t g f d w : ℝ}
    (hc : 2*h*d = h*d + t*g)
    (he : w*t = 2*j*(p*d+t*f))
    (ht : t ≠ 0) :
    h*w = 2*j*(p*g + h*f) := by
  have ha : h*d = t*g := by linarith
  have hb := scaled ha he ht
  linear_combination hb

/-- A converging cluster has a gap in its unscaled signed radius sum.
As the scale goes to zero its rescaled signed sum vanishes. -/
theorem gap {a c d b : ℝ} (ha : 0 < a)
    (hd : d = 0 ∨ 1 ≤ 2*|d|) (he : d = a*c)
    (hb : |c| ≤ b) (hs : 2*a*b < 1) : c = 0 := by
  rcases hd with h|h
  · exact (mul_eq_zero.mp (he.symm.trans h)).resolve_left ha.ne'
  · rw [he, abs_mul, abs_of_pos ha] at h
    nlinarith [mul_le_mul_of_nonneg_left hb ha.le]

/-- Polynomial coefficients evaluated at 1/2 after grouping equal products.
The variable i stands for a product index, not a node. -/
theorem half_eval {I : Type*} {u v : I → ℝ → ℝ}
    (he : ∀ i j, u i j = 2*j*v i j)
    (hu : ∀ i, u i (1/2) = 0) (i : I) : v i (1/2) = 0 := by
  have h := he i (1/2)
  rw [hu] at h
  linarith

/-- Equal products are grouped before evaluation. No distinct-products
hypothesis is needed. -/
theorem regroup {I : Type*} {u v : I → ℝ → ℝ}
    (he : ∀ i j, u i j = 2*j*v i j)
    (hu : ∀ i, u i (1/2) = 0)
    (s : Finset I) (e : I → ℝ) (j : ℕ) :
    ∑ i ∈ s, v i (1/2) * e i ^ j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [half_eval he hu, zero_mul]

theorem alternating {h g : ℕ → ℝ} (hp : ∀ i, 0 < h i)
    (he : ∀ i, h i * g (i+1) + h (i+1) * g i = 0) (i : ℕ) :
    g (i+1) / h (i+1) = -(g i / h i) := by
  rw [← neg_div]
  apply (div_eq_div_iff (hp _).ne' (hp _).ne').mpr
  linear_combination he i

/-- An eventual one-sided sign suffices, including eventual vanishing. -/
theorem alternating_zero {h g : ℕ → ℝ} (hp : ∀ i, 0 < h i)
    (he : ∀ i, h i * g (i+1) + h (i+1) * g i = 0)
    {N : ℕ} (hs : ∀ j ≥ N, 0 ≤ g j * g (j+1)) (i : ℕ) : g i = 0 := by
  have tail (j : ℕ) (hj : N ≤ j) : g j = 0 := by
    by_contra hn
    have ha := mul_pos (hp (j+1)) (sq_pos_of_ne_zero hn)
    have hb := mul_nonneg (hp j).le (hs j hj)
    nlinarith [congrArg (fun z : ℝ => z*g j) (he j)]
  have back (d j : ℕ) (hj : N ≤ j + d) : g j = 0 := by
    induction d generalizing j with
    | zero => exact tail j (by omega)
    | succ d ih =>
      have hz := ih (j+1) (by omega)
      have he' := he j
      rw [hz,mul_zero,zero_add] at he'
      exact (mul_eq_zero.mp he').resolve_left (hp _).ne'
  exact back N i (by omega)

/-- Strip the last possible finite-support error once the tail is known. -/
theorem strip {m d : ℕ} {s e : ℕ → ℝ} (hs : s m ≠ 0)
    (hz : ∀ j > d, e j = 0)
    (he : ∑ i ∈ Finset.range (m+1), s i * e (d+m-i) = 0) : e d = 0 := by
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))] at he
  · rw [Nat.add_sub_cancel] at he
    exact (mul_eq_zero.mp he).resolve_left hs
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [hz _ (by omega),mul_zero]

/-- Count of the possible product multiplicities and exceptional zero indices. -/
theorem window (L : ℕ) :
    L^2 + 2*L + (L^2+L) + L = 2*L^2+4*L := by ring

open Filter Topology

/-- Cluster half-index lemma. a is the positive normalizing scale and
a n * c n is a signed sum of half-integer radii. -/
theorem lattice_limit {a c : ℕ → ℝ} {v : ℝ}
    (ha : ∀ n, 0 < a n) (h0 : Tendsto a atTop (𝓝 0))
    (hg : ∀ n, a n*c n = 0 ∨ 1 ≤ 2*|a n*c n|)
    (hc : Tendsto c atTop (𝓝 v)) : v = 0 := by
  have ht : Tendsto (fun n => 2*|a n*c n|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul (h0.mul hc).abs
  have hz : c =ᶠ[atTop] (fun _ => (0:ℝ)) := by
    filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
    exact (mul_eq_zero.mp ((hg n).resolve_right (not_le.mpr hn))).resolve_left (ha n).ne'
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' hz.symm)

/-- Grouped identities plus the half-index lattice limits force G to vanish.
u records coefficients of H W, expanded in the individual W clusters.
v records coefficients of the shifted H,G sum before multiplication by 2j. -/
theorem grouped_vanish {I X : Type*} (s : Finset I) (e : I → ℝ) (nodes : Finset X)
    (r : X → ℝ) (a : ℕ → ℝ) (c : X → ℕ → ℝ)
    (C : X → ℝ → ℝ) (w : I → X → ℝ) (v : I → ℝ)
    (h g : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (h0 : Tendsto a atTop (𝓝 0))
    (hr : ∀ x, r x ≠ 0)
    (hg : ∀ x n, a n*c x n = 0 ∨ 1 ≤ 2*|a n*c x n|)
    (hc : ∀ x, Tendsto (c x) atTop (𝓝 (r x * C x (1/2))))
    (hid : ∀ i (j : ℝ), ∑ x ∈ nodes, w i x * C x j = 2*j*v i)
    (hev : ∀ n, ∑ i ∈ s, v i * e i ^ (n+1) =
      h n * g (n+1) + h (n+1) * g n)
    (hp : ∀ n, 0 < h n)
    {N : ℕ} (hs : ∀ j ≥ N, 0 ≤ g j * g (j+1)) (i : ℕ) : g i = 0 := by
  have hx (x : X) : C x (1/2) = 0 :=
    (mul_eq_zero.mp (lattice_limit ha h0 (hg x) (hc x))).resolve_left (hr x)
  have hv (j : I) : v j = 0 := by
    have he := hid j (1/2)
    simp only [hx, mul_zero, Finset.sum_const_zero] at he
    linarith
  refine alternating_zero hp (fun n => ?_) hs i
  rw [← hev]
  simp [hv]

end RadiusBound
