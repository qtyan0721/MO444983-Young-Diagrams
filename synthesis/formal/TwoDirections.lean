import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic
/-! Scalar consequences after the observation rows are extracted.
    MO444983 T01, direction qtyan0721, proof and code Codex (GPT-6). -/
namespace TwoDirections
variable {K : Type} [Field K]

theorem product_rule (x y u v : K) :
    (x+y)*(u+v)-(x-y)*(u-v)=2*(x*v+y*u) := by ring

theorem mixed_rule (s h a b c d : K) :
    (h*a+s*b)*(h*c+s*d)-(h*a-s*b)*(h*c-s*d) =
    2*h*s*(a*d+b*c) := by ring

theorem first_even (x y z c m : K) (hcycle : c=x*y)
    (hback : z=(m+1)*(c+x*y)-x*y) :
    z=(2*m+1)*x*y := by rw [hback, hcycle]; ring

theorem no_pair (r d x y : K) (hr : r ≠ 0) (hd : d ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (eq : r*d*x*y=0) : False :=
  (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hd) hx) hy) eq

/-- In the mixed derivative matrix use xy on the diagonal,
    x_i y_j + x_j y_i for i<j. -/
theorem symmetric_zero {I : Type} (x y : I → K)
    (diag : ∀ i, x i*y i=0)
    (off : ∀ i j, i ≠ j → x i*y j+x j*y i=0) :
    (∀ i, x i=0) ∨ (∀ i, y i=0) := by
  by_cases h : ∀ i, x i=0
  · exact Or.inl h
  right
  obtain ⟨i,hi⟩ := not_forall.mp h
  have yi := (mul_eq_zero.mp (diag i)).resolve_left hi
  intro j
  by_cases hij : i=j
  · exact hij ▸ yi
  have e := off i j hij
  rw [yi, mul_zero, add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left hi

/-- Kernel bound, with the existence of the leading weight and the
    diagonal and nonadjacent obstruction equations explicit. -/
theorem project {V : Type} [AddCommGroup V] (coord : V → ℕ → K)
    (b : ℕ) (r d : ℕ → K) (y : K) (hy : y ≠ 0)
    (sub : ∀ u v i, coord (u-v) i = coord u i - coord v i)
    (first : ∀ v : V, v ≠ 0 → ∃ i, coord v i ≠ 0 ∧
       (i=b → coord v i*y=0) ∧
       (i+2 ≠ b → i ≠ b+2 → i ≠ b →
          r i ≠ 0 ∧ d i ≠ 0 ∧ r i*d i*coord v i*y=0)) :
    Function.Injective (fun v => (coord v (b-2),coord v (b+2))) := by
  intro u v eq
  obtain ⟨el,er⟩ := Prod.mk.inj eq
  by_contra h
  obtain ⟨i,hi,diag,off⟩ := first (u-v) (sub_ne_zero.mpr h)
  rw [sub] at hi
  have ha : i+2 ≠ b := by
    intro he
    rw [← he, Nat.add_sub_cancel] at el
    exact hi (sub_eq_zero.mpr el)
  have hb : i ≠ b+2 := by
    intro he
    rw [he] at hi
    exact hi (sub_eq_zero.mpr er)
  have hc : i ≠ b := by
    intro he
    have v0 := diag he
    rw [sub] at v0
    exact (mul_ne_zero hi hy) v0
  obtain ⟨hr,hd,ez⟩ := off ha hb hc
  rw [sub] at ez
  exact no_pair _ _ _ _ hr hd hi hy ez
#print axioms product_rule
#print axioms mixed_rule
#print axioms first_even
#print axioms no_pair
#print axioms symmetric_zero
#print axioms project
end TwoDirections
