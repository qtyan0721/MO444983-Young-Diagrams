import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Two prescribed monic quadratic factors of the two reversed quintics.
All identities are division-free. The projection to a square is usable
even at a zero pivot. The elimination certificates are external.
-/
namespace TwoThree
variable {F : Type} [Field F]

def slope (a c K X : F) := a^3 - 2*a*c + a*K - 8*X
def constantTerm (a c K : F) := c^2 - (a^2+K)*c

/-- Compare coefficients of (x^2-a*x+c)(x^3+e*x^2+f*x+g)
and (x+h)(x^4+K*x^2-8*X*x+J)+R. -/
theorem quadratic {a c K X J R h e f g : F}
    (h1 : e-a=h) (h2 : f-a*e+c=K) (h3 : g-a*f+c*e=h*K-8*X)
    (h4 : c*f-a*g=J-8*X*h) (h5 : c*g=h*J+R) :
    J = -(a+h)*slope a c K X - constantTerm a c K ∧
    R=slope a c K X*(h^2+a*h+c) := by
  have he : e=h+a := by linear_combination h1
  have hf : f=K+a*e-c := by linear_combination h2
  have hg : g=h*K-8*X+a*f-c*e := by linear_combination h3
  have hj : J=c*f-a*g+8*X*h := by linear_combination -h4
  have hr : R=c*g-h*J := by linear_combination -h5
  rw [hr,hj,hg,hf,he]
  unfold slope constantTerm
  constructor <;> ring

/-- Twice the root sum and four times the product are passed to j16 and r32. -/
def j16 (a c K X h : F) :=
  -(a+2*h)*(a^3-2*a*c+4*a*K-64*X) - c^2 + (a^2+4*K)*c
def r32 (a c K X h : F) :=
  (a^3-2*a*c+4*a*K-64*X)*(4*h^2+2*a*h+c)

theorem scale (a c K X h : F) :
    j16 (2*a) (4*c) K X h = 16 * (-(a+h)*slope a c K X - constantTerm a c K) ∧
    r32 (2*a) (4*c) K X h = 32 * (slope a c K X * (h^2+a*h+c)) := by
  unfold j16 r32 slope constantTerm
  constructor <;> ring

def d4 (n t s X K : F) := n*(4*K+n^2+t^2-4*s)+2*X*t
def e4 (n t K : F) := 4*K+n^2-48*n+330-t^2
def gap (n t : F) := t^2-n^2+32*n
def w (n t s X : F) := 2*X*t-4*n*s
def z8 (n t s X : F) := X*(n^2-2*s+t^2-8*n-165)-2*n*s*t

set_option maxHeartbeats 1200000 in
theorem projections (n t s X K h : F) :
    j16 (n+t) (2*s+n*t-X) K X h - j16 (t-n) (2*s-n*t+X) K X h +
      4*z8 n t s X =
        -2*(d4 n t s X K*(2*h+t)+X*e4 n t K) ∧
    n*(r32 (n+t) (2*s+n*t-X) K X h - r32 (t-n) (2*s-n*t+X) K X h) =
      2*n*d4 n t s X K*(2*h+t)^2 - 4*n*X*gap n t*(2*h+t) +
        4*gap n t*X^2-d4 n t s X K*w n t s X := by
  unfold j16 r32 z8 d4 e4 gap w
  constructor <;> ring

theorem square {n D E X H J W : F}
    (hj : D*H+X*E=0)
    (hr : 2*n*D*H^2-4*n*X*J*H+4*J*X^2-D*W=0) :
    D^2*W=X^2*(2*n*E^2+4*J*(D+n*E)) := by
  linear_combination -D*hr + (2*n*(D*H-X*E)-4*n*X*J)*hj

theorem degenerate {n D E X H J W : F}
    (two : (2:F) ≠ 0) (hx : X ≠ 0) (hd : D=0)
    (hj : D*H+X*E=0)
    (hr : 2*n*D*H^2-4*n*X*J*H+4*J*X^2-D*W=0) :
    E=0 ∧ (J=0 ∨ n*H=X) := by
  subst D
  have he : X*E=0 := by linear_combination hj
  refine ⟨(mul_eq_zero.mp he).resolve_left hx, ?_⟩
  have hf : (2*2*X)*(J*(n*H-X))=0 := by linear_combination -hr
  have hp := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (mul_ne_zero two two) hx)
  rwa [mul_eq_zero, sub_eq_zero] at hp

theorem predict {D E X H H' : F} (hd : D ≠ 0)
    (h : D*H+X*E=0) (h' : D*H'+X*E=0) : H=H' := by
  apply mul_left_cancel₀ hd
  linear_combination h-h'


/-- A characteristic-zero obstruction leaves only finitely many possible
characteristics. Take R to be the integral polynomial ring (including
inverse variables for inequations), I the ideal of equations. -/
theorem finite_characteristics {R : Type} [CommRing R] (I : Ideal R)
    (empty : ∀ (K : Type) [Field K] [CharZero K] (f : R →+* K),
      (∀ x ∈ I, f x = 0) → False) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (f : R →+* K),
      (∀ x ∈ I, f x = 0) → p ∣ m := by
  let S : Submonoid R := {
    carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ (n:R) = x}
    one_mem' := ⟨1, one_ne_zero, Nat.cast_one⟩
    mul_mem' := by
      rintro x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a*b, mul_ne_zero ha hb, Nat.cast_mul a b⟩ }
  by_cases hd : Disjoint (I : Set R) (S : Set R)
  · obtain ⟨P,hp,hi,hs⟩ := Ideal.exists_le_prime_disjoint I S hd
    let q := Ideal.Quotient.mk P
    let K := FractionRing (R ⧸ P)
    let e := algebraMap (R ⧸ P) K
    have he : Function.Injective e := IsFractionRing.injective _ _
    have hq (x : R) (hx : x ∈ P) : q x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hx
    let hzero : CharZero K := charZero_of_inj_zero (by
      intro n hn
      by_contra hn'
      have hz : q (n:R) = 0 := he (by rw [map_natCast, map_natCast, map_zero, hn])
      exact Set.disjoint_left.mp hs (Ideal.Quotient.eq_zero_iff_mem.mp hz) ⟨n, hn', rfl⟩)
    exfalso
    apply empty K (e.comp q)
    intro x hx
    rw [RingHom.comp_apply, hq x (hi hx), map_zero]
  · rw [Set.disjoint_left] at hd
    push Not at hd
    obtain ⟨x,hx,m,hm,rfl⟩ := hd
    refine ⟨m,hm,?_⟩
    intro K _ p _ f hf
    apply (CharP.cast_eq_zero_iff K p m).mp
    rw [← map_natCast f, hf _ hx]


/-- Twice the contribution of one runner to the packed area. -/
def area2 (p i c : ℤ) := 2*i*c+p*c*(c-1)

theorem opposite (p i c d u : ℤ) :
    area2 p i (c+p*u)-area2 p i (d-p*u) =
      area2 p i c-area2 p i d+2*p*u*(2*i+p*(c+d-1)) := by
  unfold area2
  ring

/-- First shift the charge on runner 3 by p*z, compensated on
runner 4. Then opposite shifts on pairs (0,1) and (2,3) reach
every desired change of area difference in units of p. -/
theorem balance {p : ℤ} (hp : Odd p) (k l : ℤ) :
    ∃ z : ℤ, ∀ m : ℤ, ∃ a b : ℤ,
      a*(2+p*k) + b*(2+p*(l+p*z)) = m := by
  obtain ⟨t,ht⟩ := hp
  let u := t+1
  let w := k*u+1
  refine ⟨(l-k-1)*w, ?_⟩
  intro m
  refine ⟨m*(u+w*(1+p*(l-k-1)*u)), -m*w, ?_⟩
  dsimp [u,w]
  rw [ht]
  ring

end TwoThree
