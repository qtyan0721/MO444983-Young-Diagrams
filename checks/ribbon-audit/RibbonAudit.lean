import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! MO444983. Conditional rigidity of equal-length content intervals.
The character-to-moment input is an explicit hypothesis, never an axiom.
All moments are unscaled, in the half-integer convention. -/
namespace Ribbon

abbrev Seq := ℕ → ℚ
def R (k : ℕ) := 2 * (k+1)
def J (k : ℕ) := 2 * (2*k+3) + 1
def First (D E : Seq) (k : ℕ) : Prop :=
  D (J k) ≠ E (J k) ∧ ∀ i < 2*k+3, D (2*i+1) = E (2*i+1)

/-- Transpose-invariant form. For r = 2k+2 the next index q is r+2.
C is independent of the area. -/
def Laws (C : Seq) (D E : Seq) (k : ℕ) : Prop :=
  D 3 = E 3 ∧ (First D E k →
    D (R k)^2 = E (R k)^2 ∧
    D (J k) - E (J k) = 2 * (J k : ℚ) *
      (D (R k)*D (R k+2) - E (R k)*E (R k+2)) ∧
    D (R k)*D (R k+2) + E (R k)*E (R k+2) =
      (2 * ((R k : ℚ)+2) * D 1 + C k) * D (R k)^2)

def jump (c w : ℚ) (j : ℕ) := (c+w)^j - (c-w)^j

lemma mirror (c w : ℚ) (j : ℕ) :
    jump (-c) w j = -((-1 : ℚ)^j) * jump c w j := by
  unfold jump
  rw [show -c+w = (-1)*(c-w) by ring, show -c-w = (-1)*(c+w) by ring,
      mul_pow, mul_pow]
  ring

lemma symmetric {c w : ℚ} {k : ℕ} (hw : 0 < w)
    (h : jump c w (R k) = 0) : c = 0 := by
  have e : ((c+w)^2)^(k+1) = ((c-w)^2)^(k+1) := by
    rw [← pow_mul, ← pow_mul]
    exact sub_eq_zero.mp h
  have t := (pow_left_inj₀ (sq_nonneg (c+w)) (sq_nonneg (c-w))
    (Nat.succ_ne_zero k)).mp e
  have z : c * w = 0 := by linarith
  exact (mul_eq_zero.mp z).resolve_right hw.ne'

/-- If the same signed change is applied on both sides, the difference
of the mixed products fixes the leading even moment. -/
lemma aligned {x y u v a b : ℚ}
    (d : x*u-y*v ≠ 0) (s : x^2=y^2) (t : (x+a)^2=(y+a)^2)
    (e : x*u-y*v = (x+a)*(u+b)-(y+a)*(v+b)) : a=0 := by
  by_contra ha
  have eq : (x-y)*a=0 := by linarith
  have xy := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right ha)
  subst y
  have uv : (u-v)*a=0 := by linarith
  rw [sub_eq_zero.mp ((mul_eq_zero.mp uv).resolve_right ha)] at d
  exact d (sub_self _)

lemma rigid {x y u v a a' b b' : ℚ}
    (d : x*u-y*v ≠ 0) (s : x^2=y^2) (t : (x+a)^2=(y+a')^2)
    (e : x*u-y*v = (x+a)*(u+b)-(y+a')*(v+b'))
    (mirrorCase : (a'=a ∧ b'=b) ∨ (a'= -a ∧ b'= -b)) : a=0 := by
  rcases mirrorCase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact aligned d s t e
  · apply aligned (y := -y) (v := -v) (x := x) (u := u) (b := b)
    · simpa using d
    · simpa using s
    · linarith
    · linarith

lemma transfer {D E F G : Seq} (ho : ∀ i, F (2*i+1)-D (2*i+1) =
    G (2*i+1)-E (2*i+1)) (k : ℕ) : First D E k ↔ First F G k := by
  have iff (i : ℕ) : D (2*i+1) = E (2*i+1) ↔ F (2*i+1) = G (2*i+1) :=
    ⟨fun h => by linarith [ho i], fun h => by linarith [ho i]⟩
  simp only [First, J, ne_eq, iff]

theorem no_interval {C D E F G : Seq} {c d w : ℚ}
    (hw : 0 < w) (hf : ∀ j, F j = D j + jump c w j)
    (hg : ∀ j, G j = E j + jump d w j)
    {k : ℕ} (lo : Laws C D E k) (hi : Laws C F G k)
    (gap : First D E k ∨ First F G k) : False := by
  have cubes := hi.1
  rw [hf, hg, lo.1] at cubes
  unfold jump at cubes
  have h : (d-c)*(d+c)*w=0 := by linarith
  have cases : d=c ∨ d= -c := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hw.ne') with a|a
    · left; linarith
    · right; linarith
  have ho (i : ℕ) : F (2*i+1)-D (2*i+1) = G (2*i+1)-E (2*i+1) := by
    rw [hf, hg, add_sub_cancel_left, add_sub_cancel_left]
    rcases cases with h|h
    · rw [h]
    · rw [h, mirror, pow_add, pow_mul]; norm_num

  have before := gap.elim id (transfer ho k).mpr
  have after := (transfer ho k).mp before
  obtain ⟨s,p,m⟩ := lo.2 before
  obtain ⟨t,q,n⟩ := hi.2 after
  have nz : D (R k)*D (R k+2) - E (R k)*E (R k+2) ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at p
    exact before.1 (sub_eq_zero.mp p)
  have mixed : D (R k)*D (R k+2) - E (R k)*E (R k+2) =
      F (R k)*F (R k+2) - G (R k)*G (R k+2) := by
    apply mul_left_cancel₀ (show (2:ℚ) * (J k : ℚ) ≠ 0 by unfold J; positivity)
    rw [← p, ← q]
    unfold J
    linarith [ho (2*k+3)]
  simp only [hf,hg] at t mixed n
  have h0 : jump c w (R k) = 0 := by
    apply rigid nz s t mixed
    rcases cases with h|h
    · rw [h]; exact Or.inl ⟨rfl,rfl⟩
    · right
      simp [h, mirror, R, pow_add, pow_mul]
  have cz := symmetric hw h0
  have dz : d=0 := by rcases cases with h|h <;> linarith
  have xn : D (R k) ≠ 0 := by
    intro hx
    rw [hx] at s
    have hy : E (R k) = 0 := by nlinarith
    exact nz (by rw [hx,hy]; ring)
  have z (i : ℕ) : jump 0 w (2*i) = 0 := by simp [jump, pow_mul]
  rw [cz,dz, show jump 0 w (R k) = 0 from z (k+1), show R k+2=2*(k+2) by unfold R; omega, z (k+2)] at n
  rw [show R k+2=2*(k+2) by unfold R; omega] at m
  simp only [add_zero, show jump 0 w 1 = 2*w by simp [jump]; ring] at n
  have pos : 0 < 4*((R k : ℚ)+2)*w*D (R k)^2 := by positivity
  linarith only [pos,m,n]

end Ribbon
namespace Ribbon
open Finset

def content (z : ℕ × ℕ) : ℚ := (z.2 : ℚ) - z.1
def U (D : YoungDiagram) : Seq := fun j =>
  ∑ z ∈ D.cells, jump (content z) (1/2) j

/-- A skew difference with consecutive contents, once each.
No connectedness or path ordering is assumed. -/
def Strip (D F : YoungDiagram) (l : ℕ) (a : ℚ) : Prop :=
  D ≤ F ∧ ∃ f : ℕ → ℕ × ℕ, Set.InjOn f (range l) ∧
    (range l).image f = F.cells \ D.cells ∧
    ∀ i ∈ range l, content (f i) = a+i

lemma telescope (a : ℚ) (l j : ℕ) :
    (∑ i ∈ range l, jump (a+i) (1/2) j) =
    (a+l-1/2)^j - (a-1/2)^j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold jump
    rw [show a+((l : ℚ)+1)-1/2=a+l+1/2 by ring]
    ring

lemma change_U {D F : YoungDiagram} {l : ℕ} {a : ℚ} (h : Strip D F l a) (j : ℕ) :
    U F j = U D j + jump (a+l/2-1/2) (l/2) j := by
  obtain ⟨sub,f,inj,ran,vals⟩ := h
  have e := sum_sdiff (show D.cells ⊆ F.cells from sub)
    (f := fun z => jump (content z) (1/2) j)
  rw [←ran, sum_image inj, sum_congr rfl (fun i hi => by rw [vals i hi] :
      ∀ i ∈ range l, jump (content (f i)) (1/2) j = jump (a+i) (1/2) j),
      telescope] at e
  unfold U
  rw [← e, add_comm]
  congr 1
  unfold jump
  rw [show a+l/2-1/2+l/2 = a+l-1/2 by ring, show a+l/2-1/2-l/2 = a-1/2 by ring]

lemma corner {D F : YoungDiagram} (le : D ≤ F) (size : F.cells.card=D.cells.card+1) :
    ∃ a, Strip D F 1 a := by
  have eq : (F.cells \ D.cells).card = 1 := by
    rw [card_sdiff_of_subset le, size]; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp eq
  exact ⟨content z,le,fun _ => z,by simp [Set.InjOn],by simp [hz],by simp⟩

theorem no_strip {C : Seq} {D E F G : YoungDiagram} {a b : ℚ} {l k : ℕ}
    (hl : 0 < l) (hf : Strip D F l a) (hg : Strip E G l b)
    (lo : Laws C (U D) (U E) k) (hi : Laws C (U F) (U G) k)
    (gap : First (U D) (U E) k ∨ First (U F) (U G) k) : False :=
  no_interval (by positivity) (change_U hf) (change_U hg) lo hi gap

theorem no_corner {C : Seq} {D E F G : YoungDiagram} {k : ℕ}
    (h : D ≤ F) (i : E ≤ G)
    (f : F.cells.card = D.cells.card+1) (g : G.cells.card = E.cells.card+1)
    (lo : Laws C (U D) (U E) k) (hi : Laws C (U F) (U G) k)
    (gap : First (U D) (U E) k ∨ First (U F) (U G) k) : False := by
  obtain ⟨_,hf⟩ := corner h f
  obtain ⟨_,hg⟩ := corner i g
  exact no_strip (by decide) hf hg lo hi gap

end Ribbon

namespace Ribbon

/-- Reduced polynomial tests. At k=0 these come from B through degree 8,
at k=1 through degree 12 when both second moments vanish. -/
def Tests (C D E : Seq) (k : ℕ) : Prop :=
    (∀ i < 2*k+3, D (2*i+1) = E (2*i+1)) ∧
    D (R k)^2 = E (R k)^2 ∧
    D (J k) - 2 * (J k : ℚ) * D (R k)*D (R k+2) =
      E (J k) - 2 * (J k : ℚ) * E (R k)*E (R k+2) ∧
    D (R k+2)^2 - (2*((R k : ℚ)+2)*D 1+C k)*D (R k)*D (R k+2) =
      E (R k+2)^2 - (2*((R k : ℚ)+2)*D 1+C k)*E (R k)*E (R k+2)

lemma project {x y u v A : ℚ} (sq : x^2=y^2)
    (h : u^2-A*x*u=v^2-A*y*v) (d : x*u-y*v ≠ 0) :
    x*u+y*v=A*x^2 := by
  apply mul_left_cancel₀ d
  have e : x^2 * (u^2-A*x*u) = x^2 * (v^2-A*y*v) := congrArg (x^2 * ·) h
  have f : x^2 * v^2 = y^2 * v^2 := congrArg (· * v^2) sq
  linarith only [e,f]

lemma laws_of_tests {C D E : Seq} {k : ℕ} (h : Tests C D E k) : Laws C D E k := by
  obtain ⟨odd,sq,p,q⟩ := h
  refine ⟨odd 1 (by omega), fun first => ⟨sq,by linarith only [p],?_⟩⟩
  apply project sq q
  intro z
  apply first.1
  have e := congrArg (fun t : ℚ => 2 * (J k : ℚ) * t) z
  linarith only [e,p]

theorem preserve_gap_impossible {C : Seq} {D E F G : YoungDiagram} {a b : ℚ} {l k : ℕ}
    (hl : 0 < l) (hf : Strip D F l a) (hg : Strip E G l b)
    (lo : Tests C (U D) (U E) k) (hi : Tests C (U F) (U G) k) :
    U D (J k) = U E (J k) ∧ U F (J k) = U G (J k) := by
  have h := no_strip hl hf hg (laws_of_tests lo) (laws_of_tests hi)
  constructor
  · by_contra ne
    exact h (.inl ⟨ne,lo.1⟩)
  · by_contra ne
    exact h (.inr ⟨ne,hi.1⟩)

#print axioms no_interval
#print axioms change_U
#print axioms no_corner
#print axioms preserve_gap_impossible
end Ribbon
namespace Ribbon

/-- Degree-two deficit in the down generator. Inputs here are the
closed-form sums derived on paper, not the character class counts. -/
def raw (r q e : ℚ) : ℚ :=
  let l := r+q+1
  let a := r*(r+2)/2 + q*(q+2)/2 + r
  let b := (q+1-r)*(q+2-r)/2
  let c := e*r*(r+1)*(r+2)/12 + (q+r)*(q+2-r)/4 + (q+r+2)*(q-r)/4
  let h := (l+1)/2 + (q+2-r)/2 + e*(q-1)^2/12
  (l*(l+1)/2 + a+b+c+h)/2

theorem separated_coeff (r q n : ℚ) :
    raw r q 0 - 2*n + 2*(n-(r+q+1)*(r+q+2)/2) =
      -r*(4*q+r+4)/2 := by
  unfold raw
  ring

def constant (r : ℚ) :=
  let q := r+2
  q*r*(5*r+12) - ((q-1)*q^3-q*(q^2-1))/12

theorem adjacent_coeff (r n : ℚ) :
    2*(r+2)*(raw r (r+2) 1 - 3*n + 2*(n-(2*r+3)*(2*r+4)/2)) =
      -(2*(r+2)*n+constant r) := by
  unfold raw constant
  ring

theorem separated_detect {r q x z : ℚ} (hr : 0 < r) (hq : 0 < q)
    (hx : x ≠ 0) (hz : z ≠ 0) :
    -r*(4*q+r+4)/2*x*z ≠ 0 := by
  have h : 0 < 4*q+r+4 := by positivity
  exact mul_ne_zero (mul_ne_zero (div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr hr.ne') h.ne') (by norm_num)) hx) hz

theorem constants : constant 2 = 165 ∧ constant 4 = 1391 / 2 := by
  norm_num [constant]

#print axioms separated_coeff
#print axioms adjacent_coeff
#print axioms separated_detect
#print axioms constants
end Ribbon
namespace Ribbon
open YoungDiagram

noncomputable def g (D : YoungDiagram) (j : ℕ) : ℕ :=
  {c : Fin (j+1) → YoungDiagram | c 0 = D ∧ ∀ i : Fin j,
    c i.succ ≤ c i.castSucc ∧
    (c i.castSucc).cells.card = (c i.succ).cells.card + 1}.ncard

def Same (D E : YoungDiagram) : Prop :=
  D.cells.card = E.cells.card ∧ ∀ j ≤ D.cells.card, g D j = g E j

def Conj (D E : YoungDiagram) : Prop := E = D ∨ E = D.transpose

/-- This is the separate, as yet unformalized input from the paper.
The definition does not mention strips, covers, or the sought conclusion. -/
def MomentInput : Prop := ∀ D E : YoungDiagram, Same D E →
    (Conj D E ∨ ∃ k, First (U D) (U E) k) ∧
    ∀ k, Laws (fun i => constant (R i)) (U D) (U E) k

theorem two_levels (input : MomentInput)
    {D E F G : YoungDiagram} {a b : ℚ} {l : ℕ} (hl : 0 < l)
    (hf : Strip D F l a) (hg : Strip E G l b)
    (lo : Same D E) (hi : Same F G) : Conj D E ∧ Conj F G := by
  obtain ⟨x,hx⟩ := input D E lo
  obtain ⟨y,hy⟩ := input F G hi
  rcases x with x | ⟨k,h⟩
  · rcases y with y | ⟨k,h⟩
    · exact ⟨x,y⟩
    · exact (no_strip hl hf hg (hx k) (hy k) (Or.inr h)).elim
  · exact (no_strip hl hf hg (hx k) (hy k) (Or.inl h)).elim

#print axioms two_levels
end Ribbon
