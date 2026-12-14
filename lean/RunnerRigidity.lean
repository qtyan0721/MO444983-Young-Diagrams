import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Two-runner rigidity across changes of staircase (MO 444983)

A conditional algebraic criterion, not a proof of the full conjecture.
A,B and C,D are the two pairs of oriented quotient boundary series, with
the second runner transposed. They have constant term one and zero linear
term. The equal-product branch is where the relative hook data agree.
The hypothesis 'Test' records the first possible discrepancy of the
normalized deletion numbers. The implication from the census to this
hypothesis is a separate, unformalized step.

Research direction: @qtyan0721. Proof developed with Codex (GPT-6).
-/
noncomputable section
namespace RunnerRigidity
open PowerSeries Finset
abbrev R := PowerSeries ℚ

def Low (A : R) (i : ℕ) := ∀ n < i, coeff n A = 0
def Quiet (A : R) (i : ℕ) := ∀ n < i, n % 2 = 1 → coeff n A = 0
def Boundary (A : R) := coeff 0 A = 1 ∧ coeff 1 A = 0

def Test (E W S T : R) : Prop :=
  ∀ i j : ℕ, 3 ≤ i → 3 ≤ j → i % 2 = 1 → j % 2 = 1 →
    Quiet (E*S) i → Quiet (E*T) j →
    (∀ k < i+j, k % 2 = 0 → coeff k (E*W) = 0) ∧
    2 * ((i+j-2).choose (i-1) : ℚ) * coeff (i+j) (E*W) =
      coeff i (E*S) * coeff j (E*T)

variable {A B C D S T W Z E F : R} {i j : ℕ}

lemma low_mul (ha : Low A i) (hb : Low B j) : Low (A*B) (i+j) := by
  intro n hn
  rw [coeff_mul]
  apply sum_eq_zero
  intro p hp
  have := mem_antidiagonal.mp hp
  by_cases h : p.1 < i
  · rw [ha _ h, zero_mul]
  · rw [hb _ (by omega), mul_zero]

lemma lead (ha : Low A i) (hb : Low B j) :
    coeff (i+j) (A*B) = coeff i A * coeff j B := by
  rw [coeff_mul, sum_eq_single_of_mem (i,j) (mem_antidiagonal.mpr rfl)]
  intro p hp ne
  have := mem_antidiagonal.mp hp
  by_cases h : p.1 < i
  · rw [ha _ h, zero_mul]
  have lt : p.2 < j := by
    by_contra! h'
    exact ne (Prod.ext (by simp; omega) (by simp; omega))
  rw [hb _ lt,mul_zero]

lemma low_zero (a : R) : Low a 0 := by intro k hk; omega
lemma front (he : coeff 0 E = 1) (ha : Low A i) :
    coeff i (E*A) = coeff i A := by
  simpa [he] using lead (low_zero E) ha

lemma shift_delta (he : coeff 0 E = 1) (hf : coeff 0 F = 1) (ha : Low A i) :
    coeff (i+1) (E*A) - coeff (i+1) (F*A) =
      (coeff 1 E - coeff 1 F)*coeff i A := by
  have h : Low (E-F) 1 := by
    intro k hk
    rw [show k=0 by omega,map_sub,he,hf,sub_self]
  simpa [sub_mul,add_comm 1 i] using lead h ha

lemma quiet (E : R) (ha : Low A i) : Quiet (E*A) i := by
  intro n hn _
  exact low_mul (low_zero E) ha n (by omega)

lemma quiet_next (E : R) (ha : Low A i) (hi : i % 2 = 0) : Quiet (E*A) (i+1) := by
  intro n hn ho
  exact low_mul (low_zero E) ha n (by omega)

lemma cancel_low (eq : W*Z = S*T) (hz : coeff 0 Z = 4)
    (hs : Low S i) (ht : Low T j) : Low W (i+j) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hw : Low W k := fun l hl => ih l hl (by omega)
    have hd := lead hw (low_zero Z)
    rw [Nat.add_zero,eq,low_mul hs ht _ hk,hz] at hd
    linarith

lemma big_choose (hi : 3 ≤ i) (hj : 3 ≤ j) :
    (2 : ℚ) < ((i+j-2).choose (i-1) : ℚ) := by
  have h := Nat.choose_le_choose (i-1) (show i ≤ i+j-2 by omega)
  rw [show i.choose (i-1) = i from (Nat.choose_symm (show 1 ≤ i by omega)).trans
    (Nat.choose_one_right _)] at h
  exact_mod_cast (show 2 < (i+j-2).choose (i-1) by omega)

/-- The equal-product constraint forces at most one shift parameter. -/
theorem one_shift (eq : W*Z = S*T) (hz : coeff 0 Z = 4)
    (hs : Low S i) (ht : Low T j) (si : coeff i S ≠ 0) (tj : coeff j T ≠ 0)
    (li : 2 ≤ i) (lj : 2 ≤ j)
    (he : coeff 0 E = 1) (hf : coeff 0 F = 1)
    (e : Test E W S T) (f : Test F W S T) : coeff 1 E = coeff 1 F := by
  have hw := cancel_low eq hz hs ht
  have h := lead hw (low_zero Z)
  rw [Nat.add_zero,eq,hz,lead hs ht] at h
  have hn := mul_ne_zero si tj
  have hw' : coeff (i+j) W ≠ 0 := by
    intro u
    rw [u,zero_mul] at h
    exact hn h
  rcases show i % 2 = 0 ∨ i % 2 = 1 by omega with hi|hi <;>
    rcases show j % 2 = 0 ∨ j % 2 = 1 by omega with hj|hj
  · have z := (e (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)
      (quiet_next E hs hi) (quiet_next E ht hj)).1 (i+j) (by omega) (by omega)
    exact (hw' ((front he hw).symm.trans z)).elim
  · have a := (e (i+1) j (by omega) (by omega) (by omega) hj
      (quiet_next E hs hi) (quiet E ht)).2
    have b := (f (i+1) j (by omega) (by omega) (by omega) hj
      (quiet_next F hs hi) (quiet F ht)).2
    rw [show i+1+j = i+j+1 by omega, front he ht] at a
    rw [show i+1+j = i+j+1 by omega, front hf ht] at b
    rw [show i+j+1 = i+1+j by omega] at a b
    have d := shift_delta he hf hw
    rw [show coeff (i+j) W = coeff i S * coeff j T / 4 by linarith] at d
    let c : ℚ := ((i+1+j-2).choose (i+1-1) : ℚ)
    have hc : 2 < c := big_choose (i := i+1) (j := j) (by omega) (by omega)
    rw [show i+j+1 = i+1+j by omega] at d
    have p : (c-2)*(coeff 1 E-coeff 1 F)*(coeff i S*coeff j T) = 0 := by
      change 2*c*_ = _ at a b
      linear_combination 2*a - 2*b - 4*c*d + 2 * coeff j T * shift_delta he hf hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_right hn)).resolve_left
      (sub_ne_zero.mpr (ne_of_gt hc)))
  · have a := (e i (j+1) (by omega) (by omega) hi (by omega)
      (quiet E hs) (quiet_next E ht hj)).2
    have b := (f i (j+1) (by omega) (by omega) hi (by omega)
      (quiet F hs) (quiet_next F ht hj)).2
    rw [← add_assoc i j 1, front he hs] at a
    rw [← add_assoc i j 1, front hf hs] at b
    have d := shift_delta he hf hw
    rw [show coeff (i+j) W = coeff i S * coeff j T / 4 by linarith] at d
    let c : ℚ := ((i+(j+1)-2).choose (i-1) : ℚ)
    have hc : 2 < c := big_choose (i := i) (j := j+1) (by omega) (by omega)
    have p : (c-2)*(coeff 1 E-coeff 1 F)*(coeff i S*coeff j T) = 0 := by
      change 2*c*_ = _ at a b
      linear_combination 2*a - 2*b - 4*c*d + 2 * coeff i S * shift_delta he hf ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_right hn)).resolve_left
      (sub_ne_zero.mpr (ne_of_gt hc)))
  · have a := (e i j (by omega) (by omega) hi hj (quiet E hs) (quiet E ht)).2
    rw [front he hw,front he hs,front he ht,h] at a
    have hc := big_choose (i := i) (j := j) (by omega) (by omega)
    rw [mul_comm (coeff (i+j) W) 4] at a
    have bad := mul_right_cancel₀ hw' a
    linarith

lemma first_term (hs : S ≠ 0) (h0 : coeff 0 S = 0) (h1 : coeff 1 S = 0) :
    ∃ i : ℕ, 2 ≤ i ∧ Low S i ∧ coeff i S ≠ 0 := by
  have ha := coeff_order hs
  have hh : 2 ≤ S.order.toNat := by
    by_contra! hl
    rcases show S.order.toNat = 0 ∨ S.order.toNat = 1 by omega with h|h
    · rw [h,h0] at ha; contradiction
    · rw [h,h1] at ha; contradiction
  exact ⟨_,hh, fun n h => coeff_of_lt_order_toNat n h, ha⟩

def Compare (E A B C D : R) : Prop :=
  Test E (A+B-(C+D)) (A-B+(C-D)) (A-B-(C-D))

lemma two_ne_zero_R : (2 : R) ≠ 0 := by
  intro h
  have := congrArg (coeff (R := ℚ) 0) h
  rw [show (2:R) = 1+1 from one_add_one_eq_two.symm,map_add,coeff_zero_one,map_zero] at this
  norm_num at this

/-- Two different linear terms already determine the unordered pair. -/
theorem two_shifts (ha : Boundary A) (hb : Boundary B) (hc : Boundary C) (hd : Boundary D)
    (prod : A*B = C*D) (he : coeff 0 E = 1) (hf : coeff 0 F = 1)
    (diff : coeff 1 E ≠ coeff 1 F) (e : Compare E A B C D) (f : Compare F A B C D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  have eq : (A+B-(C+D)) * (A+B+(C+D)) = (A-B+(C-D)) * (A-B-(C-D)) := by
    linear_combination 4 * prod
  have hz : coeff 0 (A+B+(C+D)) = 4 := by
    simp only [map_add,ha.1,hb.1,hc.1,hd.1]
    norm_num
  have nz : A+B+(C+D) ≠ 0 := by
    intro h
    rw [h,map_zero] at hz
    norm_num at hz
  by_cases s : A-B+(C-D) = 0
  · rw [s,zero_mul] at eq
    have w := (mul_eq_zero.mp eq).resolve_right nz
    right
    constructor
    · apply sub_eq_zero.mp
      apply mul_left_cancel₀ (two_ne_zero_R)
      linear_combination w + s
    · apply sub_eq_zero.mp
      apply mul_left_cancel₀ (two_ne_zero_R)
      linear_combination w - s
  by_cases t : A-B-(C-D) = 0
  · rw [t,mul_zero] at eq
    have w := (mul_eq_zero.mp eq).resolve_right nz
    left
    constructor
    · apply sub_eq_zero.mp
      apply mul_left_cancel₀ (two_ne_zero_R)
      linear_combination w + t
    · apply sub_eq_zero.mp
      apply mul_left_cancel₀ (two_ne_zero_R)
      linear_combination w - t
  obtain ⟨i,li,hs,si⟩ := first_term s (by simp only [map_add,map_sub,ha.1,hb.1,hc.1,hd.1]; norm_num)
    (by simp [ha.2,hb.2,hc.2,hd.2])
  obtain ⟨j,lj,ht,tj⟩ := first_term t (by simp only [map_sub,ha.1,hb.1,hc.1,hd.1]; norm_num)
    (by simp [ha.2,hb.2,hc.2,hd.2])
  exact (diff (one_shift eq hz hs ht si tj li lj he hf e f)).elim
end RunnerRigidity

namespace RunnerRigidity
open Polynomial Finset PowerSeries

/-- Without an equal polynomial, even equality of *absolute* hook products
leaves at most twice the degree many shifts. -/
theorem hook_bound (p q : Polynomial ℚ) (w : ℕ)
    (hp : p.natDegree ≤ w) (hq : q.natDegree ≤ w)
    (ne : p ≠ q) (neg : p ≠ -q) (U : Finset ℚ)
    (agree : ∀ u ∈ U, (p.eval u)^2 = (q.eval u)^2) :
    U.card ≤ 2*w := by
  let f := (p-q)*(p+q)
  have hn : f ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ne) (by
    intro h
    exact neg (eq_neg_of_add_eq_zero_left h))
  have hU : U.val ⊆ f.roots := by
    intro u hu
    rw [Polynomial.mem_roots hn]
    change f.eval u = 0
    simp only [f, eval_mul, eval_sub, eval_add]
    linear_combination agree u hu
  have hm := max_le hp hq
  have h := (Polynomial.natDegree_mul_le (p := p-q) (q := p+q)).trans
    (Nat.add_le_add ((natDegree_sub_le p q).trans hm) ((natDegree_add_le p q).trans hm))
  rw [two_mul]
  exact (card_le_degree_of_subset_roots hU).trans h

/-- The two algebraic branches combined. The bridge from polynomial
identity to equality of the two boundary products is explicit input. -/
theorem exceptional_shifts {A B C D : R}
    (ha : Boundary A) (hb : Boundary B) (hc : Boundary C) (hd : Boundary D)
    (distinct : ¬ ((A = C ∧ B = D) ∨ (A = D ∧ B = C)))
    (p q : Polynomial ℚ) (w : ℕ) (hw : 0 < w)
    (hp : p.natDegree ≤ w) (hq : q.natDegree ≤ w)
    (bridge : p = q ∨ p = -q → A*B = C*D)
    (U : Finset ℚ) (agree : ∀ u ∈ U, (p.eval u)^2 = (q.eval u)^2)
    (pass : ∀ u ∈ U, ∃ E : R, PowerSeries.coeff 0 E = 1 ∧
      PowerSeries.coeff 1 E = u ∧ Compare E A B C D) :
    U.card ≤ 2*w := by
  by_cases h : p = q ∨ p = -q
  · have one : U.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      obtain ⟨E,he,ue,e⟩ := pass u hu
      obtain ⟨F,hf,vf,f⟩ := pass v hv
      by_contra huv
      apply distinct
      exact two_shifts ha hb hc hd (bridge h) he hf (by rwa [ue,vf]) e f
    omega
  · exact hook_bound p q w hp hq (fun e => h (.inl e)) (fun e => h (.inr e)) U agree
end RunnerRigidity
