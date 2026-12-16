import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Filtered
variable {R : Type*} [CommRing R]

/-- A predicate indexed by an upper bound on the weight. -/
abbrev Piece (R : Type*) := ℕ → R → Prop

/-- Closure properties of a filtered ideal relative to a ring filtration. -/
structure Closed (W I : Piece R) : Prop where
  add : ∀ {n x y}, I n x → I n y → I n (x+y)
  neg : ∀ {n x}, I n x → I n (-x)
  mul : ∀ {n m x y}, W n x → I m y → I (n+m) (x*y)

/-- A list of generators, used once for the ideal and once for its product
with a second filtered ideal. -/
def SpanBy (W : Piece R) : List (ℕ × R) → Piece R
  | [] => fun _ x => x = 0
  | (k,g)::L => fun n x => SpanBy W L n x ∨
      ∃ m t a, n = k+m ∧ W m t ∧ SpanBy W L n a ∧ x = a + g*t

/-- Filtered injectivity modulo the other ideal and the preceding generators. -/
def Regular (W J : Piece R) : List (ℕ × R) → Prop
  | [] => True
  | (k,g)::L => Regular W J L ∧ W k g ∧ Closed W (SpanBy W L) ∧
      ∀ m t a, W m t → SpanBy W L (k+m) a → J (k+m) (a+g*t) →
      ∃ s b, J m s ∧ SpanBy W L m b ∧ t = s+b

/-- An integral, weight-preserving intersection-to-product argument.
No inversion of 2 is used. -/
theorem product_of_intersection (W J : Piece R) (hc : Closed W J)
    (L : List (ℕ × R)) (hr : Regular W J L)
    {n : ℕ} {x : R} (hi : SpanBy W L n x) (hj : J n x) :
    SpanBy J L n x := by
  induction L generalizing n x with
  | nil => exact hi
  | cons kg L ih =>
    obtain ⟨k,g⟩ := kg
    rw [Regular] at hr
    obtain ⟨r,w,c,h⟩ := hr
    rw [SpanBy] at hi ⊢
    rcases hi with h0 | ⟨m,t,a,rfl,ht,ha,rfl⟩
    · exact Or.inl (ih r h0 hj)
    obtain ⟨s,b,hs,hb,rfl⟩ := h m t a ht ha hj
    have h1 : J (k+m) (a + g*b) := by
      have hh := hc.add hj (hc.neg (hc.mul w hs))
      rwa [show a + g*(s+b) + -(g*s) = a + g*b by ring] at hh
    exact Or.inr ⟨m,s,a+g*b,rfl,hs,ih r (c.add ha (c.mul w hb)) h1, by ring⟩

/-- Propagate absence of 2-torsion one generator at a time.
If 2x = gy modulo the previous ideal, regularity modulo 2 yields y = 2z. -/
theorem two_step (g : R) (cancel : ∀ x : R, 2*x=0 → x=0)
    (modreg : ∀ y : R, (2:R) ∣ g*y → (2:R) ∣ y)
    (x : R) (h : g ∣ 2*x) : g ∣ x := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,rfl⟩ := modreg y ⟨x,hy.symm⟩
  refine ⟨z,sub_eq_zero.mp (cancel _ ?_)⟩
  rw [mul_sub,hy]
  ring

/-- The residue at the first weight of a normalized difference. -/
theorem first_weight {K : Type*} [CommRing K] (u v : ℕ → K)
    (a b : ℕ) (hu : ∀ i < a, u i = 0) (hv : ∀ i < b, v i = 0)
    (i j : ℕ) (h : i+j ≤ a+b) (c : K) :
    u i * v j * c = if i=a ∧ j=b then u a*v b*c else 0 := by
  split
  · next e => rw [e.1,e.2]
  · have : i<a ∨ j<b := by omega
    rcases this with h1|h2
    · rw [hu i h1,zero_mul,zero_mul]
    · rw [hv j h2,mul_zero,zero_mul]

#print axioms product_of_intersection
#print axioms two_step
#print axioms first_weight
end Filtered
