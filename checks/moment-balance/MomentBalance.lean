import Std

/-! Algebraic consequences of MO 444983 profile equalities.
The four row identities use integer moments M k = 2^k U_k.
The formal argument starts with these four identities as hypotheses.
The finite moment separation lemmas work on arbitrary lists, including repeated nodes.
-/
namespace MomentBalance

theorem cancelFactor {x y : Int} (hx : x ≠ 0) (h : x*y=0) : y=0 :=
  (Int.mul_eq_zero.mp h).resolve_left hx

/-- d is the fourth difference and s the fourth sum. The seventh and
ninth differences are g and i. The two sixth moments enter only via f. -/
theorem rows (n a y d s f g i : Int) (ha : a ≠ 0) (hd : d ≠ 0)
    (h7 : g = 28*a*d)
    (h8 : s*d - 64*g + (1132-32*n)*a*d = 0)
    (h9 : i + 36*(77-2*n)*g + 72*(36*n-511)*a*d - 36*a*f - 27*s*d = 0)
    (h10 : -5*i + 120*a*f + 4*(74*n-1305)*g +
      (56484-6290*n+76*n^2-y)*a*d + (57-2*n)*s*d = 0) :
    s=(660+32*n)*a ∧ i=36*a*f+(288*n-23004)*a*d ∧
    60*f=(12*n^2+1062*n+62964-y)*d := by
  have h : d*(s-(660+32*n)*a)=0 := by grind
  have hs := cancelFactor hd h
  have hi : i=36*a*f+(288*n-23004)*a*d := by grind
  have h' : a*(60*f-(12*n^2+1062*n+62964-y)*d)=0 := by grind
  have hf := cancelFactor ha h'
  exact ⟨by omega,hi,by omega⟩

/-- Above the cubic threshold, separated quartic moments force the
opposite strict ordering of the sixth moments, without any division. -/
theorem reversal (n y left4 right4 left6 right6 : Int)
    (balance : 60*(left6-right6)=(12*n^2+1062*n+62964-y)*(left4-right4))
    (large : 12*n^2+1062*n+62964 < y) (order4 : right4 < left4) :
    left6 < right6 := by
  have h := Int.mul_pos (show 0 < y-(12*n^2+1062*n+62964) by omega)
    (show 0 < left4-right4 by omega)
  have e : 60*(right6-left6)=(y-(12*n^2+1062*n+62964))*(left4-right4) := by grind
  omega

open Lean.Grind
variable {K : Type} [Field K]

theorem cancel {a b c : K} (nz : a ≠ 0) (e : a*b=a*c) : b=c := by
  have h : a*(b-c)=0 := by grind
  have hh := (Field.of_mul_eq_zero h).resolve_left nz
  grind

/-- An identity on adjacent rows propagates with no division by t j. -/
theorem proportional (h t : Nat → K)
    (nz : ∀ j, h j ≠ 0)
    (step : ∀ j, h (j+1)*t j = t (j+1)*h j)
    (j : Nat) : h j * t 0 = t j * h 0 := by
  induction j with
  | zero => grind
  | succ j ih =>
    have hs := step j
    apply cancel (nz j)
    calc
      _ = h (j+1)*(h j*t 0) := by grind
      _ = h (j+1)*(t j*h 0) := by rw [ih]
      _ = (h (j+1)*t j)*h 0 := by grind
      _ = _ := by rw [hs]; grind

def moment (l : List (K × K)) (j : Nat) : K :=
  l.foldr (fun p v => p.2 * p.1^j + v) 0

theorem shift (l : List (K × K)) (r : K) (j : Nat) :
    moment (l.map (fun p => (p.1, p.2*(p.1-r)))) j =
    moment l (j+1) - r*moment l j := by
  induction l with
  | nil => simp [moment]; grind
  | cons p l ih =>
    simp only [moment, List.map_cons, List.foldr_cons, Semiring.pow_succ] at *
    rw [ih]
    grind

/-- Isolate one node from length l + 1 measurements. Other nodes may coincide. -/
theorem isolate (l : List (K × K)) (x w : K)
    (apart : ∀ p ∈ l, x ≠ p.1)
    (van : ∀ j ≤ l.length, w*x^j + moment l j = 0) : w = 0 := by
  cases l with
  | nil =>
    have v := van 0 (by simp)
    simp only [moment,List.foldr_nil,Semiring.pow_zero,Semiring.mul_one] at v
    grind
  | cons p l =>
    have key : ∀ (l' : List (K × K)), l' = l.map (fun q => (q.1,q.2*(q.1-p.1))) →
        (∀ j ≤ l'.length, w*(x-p.1)*x^j + moment l' j = 0) := by
      intro l' hh j hj
      subst l'
      simp only [List.length_map] at hj
      rw [shift]
      have u := van j (by simp; omega)
      have v := van (j+1) (by simp; omega)
      simp only [moment, List.foldr_cons, Semiring.pow_succ] at u v ⊢
      grind
    have e : x-p.1 ≠ 0 := by
      have h := apart p (by simp)
      grind
    have ap : ∀ v ∈ l.map (fun q => (q.1,q.2*(q.1-p.1))), x ≠ v.1 := by
      intro v hv
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
      exact apart q (List.mem_cons_of_mem p hq)
    have eq := isolate _ x (w*(x-p.1)) ap (key _ rfl)
    exact (Field.of_mul_eq_zero eq).resolve_right e
termination_by l.length
decreasing_by simp_wf; simp_all

/-- Rigidity from adjacent determinants, in any field. Nodes are squared radii;
    u and v are the two weights at x. The other node weights are supplied in
    their difference after cross-multiplication by the initial values. -/
theorem adjacentWeights (h t : Nat → K) (x u v : K) (l : List (K × K))
    (nz : ∀ j, h j ≠ 0)
    (step : ∀ j, h (j+1)*t j = t (j+1)*h j)
    (apart : ∀ p ∈ l, x ≠ p.1)
    (rep : ∀ j ≤ l.length, h j * t 0 - t j * h 0 =
      (u*t 0-v*h 0)*x^j + moment l j) :
    u*t 0=v*h 0 := by
  have e : u*t 0-v*h 0 = 0 := by
    apply isolate l x _ apart
    intro j hj
    rw [← rep j hj, proportional h t nz step j]
    grind
  grind

#print axioms rows
#print axioms reversal
#print axioms proportional
#print axioms isolate
#print axioms adjacentWeights
end MomentBalance
