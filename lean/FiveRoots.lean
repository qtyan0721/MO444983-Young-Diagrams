import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
Projection of the two degree-five root conditions.  Polynomial rows,
degree bounds, resultants and exceptional GCDs are externally certified.
-/
namespace FiveRoots
variable {F : Type} [Field F]

/-- The two evaluations force two relations without dividing by h, L,
e or the individual linear factors. P is A+D in the paper. -/
theorem project {n t h e L P E C : F}
    (unit : (2:F) ≠ 0) (hn : n ≠ 0) (ht : t ≠ 0)
    (left : (n+t+2*h)*(2*P+n*t*e)=8*n*t*L)
    (right : (-n+t+2*h)*(2*P-n*t*e)=8*n*t*L)
    (hE : 2*E = -2*P-t^2*e)
    (hC : 4*C = -4*E+(n^2-t^2)*e-8*n*L) :
    E=e*t*h ∧ C=e*h^2 := by
  have hs : 2*P+(t+2*h)*t*e=0 := by
    apply mul_left_cancel₀ (mul_ne_zero unit hn)
    linear_combination left - right
  have he : E=e*t*h := by
    apply mul_left_cancel₀ unit
    linear_combination hE - hs
  have hu : (n^2-(t+2*h)^2)*e=8*n*L := by
    apply mul_left_cancel₀ ht
    linear_combination left - (n+t+2*h)*hs
  refine ⟨he, ?_⟩
  have nz : (4:F) ≠ 0 := by
    rw [show (4:F)=2*2 by ring]
    exact mul_ne_zero unit unit
  apply mul_left_cancel₀ nz
  linear_combination hC + hu - 4*he

theorem eliminate {e t h L g E C : F} (he : E=e*t*h)
    (hc : C=e*h^2) (hg : g=L*h^2) :
    g*e-L*C=0 ∧ E^2-t^2*e*C=0 ∧
    ∀ a b c d : F, a+b*L*t*h+c*L*h^2+d*L*h^4=0 →
      e*(a+c*g)+b*E*L+d*g*C=0 := by
  rw [he,hc,hg]
  refine ⟨by ring,by ring,?_⟩
  intro a b c d eq
  linear_combination e*eq

/-- Reverse the root calculation for a single signed pair. -/
theorem offsets (n t k : F) :
    let a := (n+t)
    let b := (n-t)
    let za := n*t*(n^2+t^2-8*n-165)
    let α := a^4+4*k*a^2-64*n*t*a-2*za
    let β := b^4+4*k*b^2+64*n*t*b+2*za
    α - β = 4*n*t*(4*k+n^2+t^2-24*n+165) ∧
    α + β = 2*(n^4+6*n^2*t^2+t^4)+8*k*(n^2+t^2)-128*n*t^2 := by
  dsimp
  constructor <;> ring

/-- Output of the finite field polynomial GCDs, represented by their
linear roots reduced to natural numbers. -/
def remaining (p n y : ℕ) : Prop :=
  (p=29 ∧ n=24 ∧ y=14) ∨ (p=367 ∧ n=0) ∨ (p=18059 ∧ n=0) ∨
  (p=61231 ∧ n=32844 ∧ y=4657) ∨
  (p=3589661 ∧ n=385624 ∧ y=492083) ∨
  (p=4156183 ∧ n=1419295 ∧ y=2438478)

theorem collapse {p n y : ℕ} (h : remaining p n y) :
    n=0 ∨ (n^3+3*n*y+189*n)%p=(6*n^2+88992)%p := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals first | exact Or.inl rfl | decide


/- Weighted finite differences. Over the prime field vanishing second
differences in the unknown block imply affinity by repeated addition. -/
abbrev Vec (F : Type) := ℕ → F
def term (x : Vec F) : List ℕ → F
  | [] => 1
  | j :: js => x j * term x js
def starts (a : Vec F) (r : ℕ) : Prop := ∀ j, j < r → a j = 0

theorem unchanged {a : Vec F} {r : ℕ} (ha : starts a r)
    (x : Vec F) (l : List ℕ) (h : l.sum < r) : term (x+a) l = term x l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.sum_cons] at h
    simp only [term, Pi.add_apply, ha j (by omega), add_zero, ih (by omega)]

def mixed (x a b : Vec F) (l : List ℕ) : F :=
  term (x+a+b) l - term (x+a) l - term (x+b) l + term x l

theorem mixed_zero {a b : Vec F} {r s : ℕ} (ha : starts a r) (hb : starts b s)
    (x : Vec F) (l : List ℕ) (h : l.sum < r+s) : mixed x a b l = 0 := by
  induction l with
  | nil => simp [mixed, term]
  | cons j l ih =>
    rw [List.sum_cons] at h
    have qa : a j * (term (x+a+b) l - term (x+a) l) = 0 := by
      by_cases hj : j < r
      · rw [ha j hj, zero_mul]
      rw [unchanged hb (x+a) l (by omega), sub_self, mul_zero]
    have qb : b j * (term (x+a+b) l - term (x+b) l) = 0 := by
      by_cases hj : j < s
      · rw [hb j hj, zero_mul]
      rw [add_right_comm x a b, unchanged ha (x+b) l (by omega), sub_self, mul_zero]
    have q := ih (by omega)
    unfold mixed at q ⊢
    simp only [term, Pi.add_apply]
    linear_combination x j * q + qa + qb

/-- If the fixed difference starts at r, the unknowns at s, each
monomial of weight below r+2s contributes an affine function. -/
theorem affine_block {a b c : Vec F} {r s : ℕ}
    (ha : starts a r) (hb : starts b s) (hc : starts c s)
    (x : Vec F) (l : List ℕ) (h : l.sum < r+2*s) :
    mixed (x+a) b c l = mixed x b c l := by
  induction l with
  | nil => simp [mixed, term]
  | cons j l ih =>
    rw [List.sum_cons] at h
    have qa : a j * mixed (x+a) b c l = 0 := by
      by_cases hj : j < r
      · rw [ha j hj, zero_mul]
      rw [mixed_zero hb hc _ l (by omega), mul_zero]
    have qb : b j * mixed (x+b) a c l = 0 := by
      by_cases hj : j < s
      · rw [hb j hj, zero_mul]
      rw [mixed_zero ha hc _ l (by omega), mul_zero]
    have qc : c j * mixed (x+c) a b l = 0 := by
      by_cases hj : j < s
      · rw [hc j hj, zero_mul]
      rw [mixed_zero ha hb _ l (by omega), mul_zero]
    have q := ih (by omega)
    unfold mixed at q qa qb qc ⊢
    rw [add_right_comm x b a] at qb
    rw [add_right_comm x c a, add_right_comm (x+a) c b, add_right_comm x c b] at qc
    simp only [term, Pi.add_apply]
    linear_combination x j * q + qa + qb + qc

end FiveRoots
