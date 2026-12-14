import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

/-!
Eliminating the last mixed variable in the weight-five comparison for
MO 444983. No assumption about the number of equations or nonzero pivots.
The computational resultant certificates are external to Lean.
-/
namespace UniformFive
variable {F : Type} [Field F] {ι : Type}

/-- All squares and all two-row minors suffice as soon as the independent
quadratic constraint has a root. In particular a vanishing column of
coefficients introduces no exceptional characteristic. -/
theorem affine_iff (a b : ι → F) {W C y : F} (hw : W ≠ 0)
    (hs : ∃ t : F, W*t^2 = y*C) :
    (∃ t : F, W*t^2 = y*C ∧ ∀ i, a i + b i*t = 0) ↔
    (∀ i, W*a i^2 = y*C*b i^2) ∧
    (∀ i j, a i*b j = b i*a j) := by
  constructor
  · rintro ⟨t, ht, he⟩
    constructor
    · intro i
      linear_combination W*(a i-b i*t)*he i + (b i)^2*ht
    · intro i j
      linear_combination b j*he i - b i*he j
  rintro ⟨h, m⟩
  by_cases hb : ∃ j, b j ≠ 0
  · obtain ⟨j,hj⟩ := hb
    refine ⟨-a j/b j, ?_, ?_⟩
    · rw [div_pow, neg_sq, ← mul_div_assoc, h j, mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)]
    intro i
    apply mul_right_cancel₀ hj
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hj, m i j]
    ring
  · obtain ⟨t,ht⟩ := hs
    refine ⟨t,ht,fun i => ?_⟩
    have hi : b i = 0 := by by_contra hn; exact hb ⟨i,hn⟩
    have hz : a i ^ 2 = 0 := (mul_eq_zero.mp (by simpa [hi] using h i :
        W*a i^2 = 0)).resolve_left hw
    simp [hi]
    by_contra hne
    exact pow_ne_zero 2 hne hz

/-- At W=0 any pair of linear rows yields a projective point. This
identity includes rank loss, without dividing by a determinant. -/
theorem cross {a b c d e f V T : F}
    (u : a*V+b*T+c=0) (v : d*V+e*T+f=0) :
    b*f-c*e=V*(a*e-b*d) ∧ c*d-a*f=T*(a*e-b*d) := by
  constructor
  · linear_combination b*v-e*u
  · linear_combination d*u-a*v

theorem cross_square {i j k V T y : F} (hi : i=V*k) (hj : j=T*k)
    (ht : T^2=y*V) : j^2=y*i*k := by
  rw [hi,hj,mul_pow,ht]
  ring

theorem homogenize {i j k V T a b c d e f : F} (hi : i=V*k) (hj : j=T*k)
    (h : a*V^2+b*V*T+c*T^2+d*V+e*T+f=0) :
    a*i^2+b*i*j+c*j^2+d*i*k+e*j*k+f*k^2=0 := by
  rw [hi,hj]
  linear_combination k^2*h

/-- A common root of the two specialized polynomials survives the
Euclidean step. Remainder and quotient may already have been mapped
from a composite residue ring. -/
theorem remainder {a b r q : F} (h : a=b*q+r) : a=0 ∧ b=0 ↔ b=0 ∧ r=0 := by
  subst a
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨hb,by simpa [hb] using ha⟩
  · rintro ⟨hb,hr⟩
    simp [hb,hr]

/-- Every prime of a composite modulus is covered even when the two
new moduli share factors or powers supported on the first are removed. -/
theorem cover {p m d v k : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : m ∣ d^k*v) : p ∣ d ∨ p ∣ v := by
  rcases hp.dvd_mul.mp (hm.trans h) with hd|hv
  · exact Or.inl (hp.dvd_of_dvd_pow hd)
  · exact Or.inr hv

end UniformFive
