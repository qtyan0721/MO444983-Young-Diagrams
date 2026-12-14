import TwoThree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Int.GCD

/-!
A uniform prefix principle for polynomial observations, its characteristic
transfer, a scalar recurrence test and area balancing at arbitrary precision.
The factorial-minor representation and differential system are external.
-/
namespace AllWeights

def upto {R : Type} [CommRing R] (a : ℕ → R) (k : ℕ) : Ideal R :=
  Ideal.span {x | ∃ i ≤ k, a i = x}

theorem finitePrefix {R : Type} [CommRing R] [IsNoetherianRing R] (a : ℕ → R) :
    ∃ k, ∀ (S : Type) [CommRing S] (f : R →+* S),
      (∀ i ≤ k, f (a i) = 0) → ∀ i, f (a i) = 0 := by
  let F : ℕ →o Submodule R R :=
    ⟨upto a, fun _ _ h => Ideal.span_mono (by
      rintro x ⟨j,hj,rfl⟩
      exact ⟨j,hj.trans h,rfl⟩)⟩
  obtain ⟨k,hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance F
  refine ⟨k, ?_⟩
  intro S _ f h i
  have hker : F k ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro x ⟨j,hj,rfl⟩
    exact RingHom.mem_ker.mpr (h j hj)
  rw [hk (max k i) (le_max_left _ _)] at hker
  apply RingHom.mem_ker.mp
  apply hker
  exact Ideal.subset_span (s := {x | ∃ j ≤ max k i, a j = x}) ⟨i,le_max_right _ _,rfl⟩

abbrev Coord (d : ℕ) := MvPolynomial (Fin d) ℤ

/-- A nonvanishing condition can be encoded by an inverse variable in
the side ideal. No size bound or degree bound on the observations. -/
theorem transfer {d : ℕ} (a : ℕ → Coord d) (I : Ideal (Coord d))
    (h : ∀ (K : Type) [Field K] [CharZero K] (f : Coord d →+* K),
       (∀ x ∈ I, f x = 0) → (∀ i, f (a i) = 0) → False) :
    ∃ k m : ℕ, m ≠ 0 ∧ ∀ (K : Type) [Field K] (p : ℕ) [CharP K p]
      (f : Coord d →+* K), (∀ x ∈ I, f x = 0) →
      (∀ i ≤ k, f (a i) = 0) → p ∣ m := by
  obtain ⟨k,hk⟩ := finitePrefix a
  let J := I ⊔ upto a k
  have hh : ∀ (K : Type) [Field K] [CharZero K] (f : Coord d →+* K),
      (∀ x ∈ J, f x = 0) → False := by
    intro K _ _ f hf
    apply h K f (fun x hx => hf x ((show I ≤ J from le_sup_left) hx))
    apply hk K f
    intro i hi
    apply hf
    apply (show upto a k ≤ J from le_sup_right)
    exact Ideal.subset_span (s := {x | ∃ j ≤ k, a j = x}) ⟨i,hi,rfl⟩
  obtain ⟨m,hm,hf⟩ := TwoThree.finite_characteristics J hh
  refine ⟨k,m,hm,?_⟩
  intro K _ p _ f hi ha
  have hj : J ≤ RingHom.ker f := by
    apply sup_le
    · exact fun x hx => RingHom.mem_ker.mpr (hi x hx)
    · apply Ideal.span_le.mpr
      rintro x ⟨i,hi',rfl⟩
      exact RingHom.mem_ker.mpr (ha i hi')
  exact hf K p f (fun _ hx => RingHom.mem_ker.mp (hj hx))

/-- Coefficient form of an Euler differential operator with polynomial
coefficients. A first difference must occur at a root of the initial polynomial. -/
theorem zero_test {K : Type} [Field K] (a : ℕ → K) (P : ℕ → ℕ → K) (r k : ℕ)
    (eqn : ∀ n, P 0 n * a n +
      (∑ j ∈ Finset.range r, if j < n then P (j+1) (n-(j+1)) * a (n-(j+1)) else 0) = 0)
    (regular : ∀ n > k, P 0 n ≠ 0)
    (init : ∀ n ≤ k, a n = 0) : ∀ n, a n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ k
    · exact init n hn
    have hs : (∑ j ∈ Finset.range r,
        if j < n then P (j+1) (n-(j+1)) * a (n-(j+1)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      split
      · rw [ih _ (by omega),mul_zero]
      · rfl
    have he := eqn n
    rw [hs,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (regular n (by omega))

def energy (p i c : ℤ) := 2*i*c+p*c*(c-1)

theorem shift (p Q i c d u : ℤ) :
    energy p i (c+Q*u) - energy p i (d-Q*u) =
    energy p i c - energy p i d + 2*Q*u*(2*i+p*(c+d-1)) := by
  unfold energy
  ring

/-- If the second slope can be changed by any multiple of p^s, we
can realize any integral change in units of the lifting precision. -/
theorem balance {p : ℤ} (hp : Odd p) (k b : ℤ) (s : ℕ) :
    ∃ z : ℤ, ∀ m : ℤ, ∃ x y : ℤ, x*(2+p*k)+y*(b+p^s*z)=m := by
  have h : IsCoprime (2:ℤ) p := by
    obtain ⟨u,hu⟩ := hp
    exact ⟨-u,1,by rw [hu];ring⟩
  obtain ⟨u,v,hu⟩ := (h.add_mul_left_left k).pow_right (n:=s)
  refine ⟨v*(1-b),fun m => ⟨m*u*(1-b),m,?_⟩⟩
  linear_combination m*(1-b)*hu

/-- The initial Euler polynomial provides a finite zero test in every
characteristic-zero field, including function fields of components. -/
theorem euler_bound {K : Type} [Field K] [CharZero K] (P : ℕ → Polynomial K)
    (hp : P 0 ≠ 0) (r : ℕ) :
    ∃ k : ℕ, ∀ a : ℕ → K,
      (∀ n : ℕ, (P 0).eval (n:K) * a n +
      (∑ j ∈ Finset.range r, if j < n then
        (P (j+1)).eval ((n-(j+1) : ℕ):K) * a (n-(j+1)) else 0) = 0) →
      (∀ n ≤ k, a n = 0) → ∀ n, a n = 0 := by
  have hf : {n : ℕ | (P 0).IsRoot (n:K)}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hp).preimage (Nat.cast_injective (R:=K)).injOn
  obtain ⟨k,hk⟩ := hf.bddAbove
  refine ⟨k,fun a he hi => zero_test a (fun j n => (P j).eval (n:K)) r k he ?_ hi⟩
  intro n hn hz
  exact (not_le.mpr hn) (hk (show (P 0).IsRoot (n:K) from hz))

/-- A first unequal moment is bounded by the weight and p-1.
This lemma uses the two possible orders at such a moment. -/
def horizon (t : ℕ) := max t (4*(t/2))

theorem first_orders {t j : ℕ} (hj : j ≤ t) :
    j ≤ horizon t ∧ (j%2=0 → 2*j ≤ horizon t) := by
  unfold horizon
  omega

/-- In the unequal-index case the first tied order, and its next
coefficient, both lie in the short observation window. -/
theorem tied_orders {r q t : ℕ} (hr : r < q) (er : r%2=0) (eq : q%2=0)
    (hq : q ≤ t) : r+q+2 ≤ horizon t ∧ r+2 ≤ 2*(t/2) := by
  unfold horizon
  omega

theorem resonance_window {p r q t : ℕ}
    (hr : r+4 ≤ q) (eq : q%2=0) (hq : q ≤ t)
    (slope : 4*q+r+4=2*p) : 2*p ≤ 5*(2*(t/2)) := by
  omega

end AllWeights
