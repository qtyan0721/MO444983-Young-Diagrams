import Std

/-!
The finite weighted inequality used in §9. One atom at x = 1 of mass
one is singled out. Each remaining pair is (mass, node), e.g. the mass
at x is p_x x^(3/2), reduced by one at the distinguished node.
-/
namespace MovingZeros
open Lean.Grind
variable {K : Type} [Field K]
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def weighted (f : K → K) : List (K × K) → K
  | [] => 0
  | (w,x)::l => w*f x + weighted f l

theorem squares (l : List (K × K)) (t : K)
    (h : ∀ a ∈ l, 0 ≤ a.1) :
    0 ≤ 4 * (weighted (fun x => x^2) l - t * weighted id l)
      + weighted (fun _ => 1) l * t^2 := by
  induction l with
  | nil => simp only [weighted]; grind
  | cons a l ih =>
    obtain ⟨w,x⟩ := a
    have hw : 0 ≤ w := h (w,x) (by simp)
    have hs : 0 ≤ w * (2*x - t)^2 := OrderedRing.mul_nonneg hw OrderedRing.sq_nonneg
    have hr := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [weighted,id]
    grind

theorem weighted_bound (l : List (K × K)) (t : K)
    (h : ∀ a ∈ l, 0 ≤ a.1) :
    4*(1-t) - weighted (fun _ => 1) l * t^2 ≤
      4 * ((1 + weighted (fun x => x^2) l) - t * (1 + weighted id l)) := by
  have hs := squares l t h
  grind

theorem ratio_bound (l : List (K × K)) (t r : K)
    (h : ∀ a ∈ l, 0 ≤ a.1)
    (hr : r^2 = 1 + weighted (fun _ => 1) l) (ht : (1+r)*t = 2) :
    t * (1 + weighted id l) ≤ 1 + weighted (fun x => x^2) l := by
  have hs := weighted_bound l t h
  have eq : 4*(1-t) - weighted (fun _ => 1) l * t^2 = 0 := by
    have e : r*t = 2 - t := by grind
    have f : (r*t)^2 = (2-t)^2 := congrArg (fun x : K => x^2) e
    have g := congrArg (fun x : K => x*t^2) hr
    grind
  grind

#print axioms weighted_bound
#print axioms ratio_bound
end MovingZeros
