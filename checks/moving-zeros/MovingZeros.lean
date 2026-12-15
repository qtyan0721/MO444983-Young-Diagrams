import Std

/-!
MO444983. A formal power series step in the moving-index argument.
A list [x₁,...,xₘ] represents P(z) = ∏ (1 - xᵢ z), with repetitions.
Given P V = b z P', prove Vₙ = -b ∑ xᵢⁿ (n > 0) and exclude zeros
over an ordered field with all xᵢ positive and b nonzero.
The passage from diagrams to the series equation and the location of
the roots remain separate mathematical inputs.
-/
namespace MovingZeros
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K]

def unitSeries (K : Type) [Field K] : Nat → K
  | 0 => 1
  | _+1 => 0

def cut (x : K) (v : Nat → K) : Nat → K
  | 0 => v 0
  | n+1 => v (n+1) - x*v n

def act : List K → (Nat → K) → (Nat → K)
  | [], v => v
  | x::l, v => cut x (act l v)

def euler (v : Nat → K) (n : Nat) : K := (n : K)*v n

def geom (x : K) : Nat → K
  | 0 => 0
  | n+1 => x^(n+1)

def powerSum : List K → Nat → K
  | [], _ => 0
  | x::l, n => geom x n + powerSum l n

def push (c : K) (v : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => c*v n

theorem cut_cancel (x : K) {v w : Nat → K} (h : cut x v = cut x w) : v = w := by
  funext n
  induction n with
  | zero => exact congrFun h 0
  | succ n ih =>
    have e := congrFun h (n+1)
    simp only [cut, ih] at e
    grind

theorem act_cancel (l : List K) {v w : Nat → K} (h : act l v = act l w) : v = w := by
  induction l with
  | nil => exact h
  | cons x l ih => exact ih (cut_cancel x h)

theorem cut_comm (x y : K) (v : Nat → K) : cut x (cut y v) = cut y (cut x v) := by
  funext n
  match n with
  | 0 => rfl
  | 1 => simp only [cut]; grind
  | n+2 => simp only [cut]; grind

theorem act_cut (x : K) (l : List K) (v : Nat → K) :
    act l (cut x v) = cut x (act l v) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [act,ih]; exact cut_comm _ _ _

theorem act_push (x : K) (l : List K) (v : Nat → K) :
    act l (push x v) = push x (act l v) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [act,ih]
    funext n
    match n with
    | 0 => rfl
    | 1 => simp only [push,cut]; grind
    | n+2 => simp only [push,cut]; grind

theorem act_add (l : List K) (v w : Nat → K) :
    act l (fun i => v i + w i) = fun i => act l v i + act l w i := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [act,ih]
    funext n
    cases n <;> simp only [cut] <;> grind

theorem act_mul (l : List K) (c : K) (v : Nat → K) :
    act l (fun i => c*v i) = fun i => c*act l v i := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [act,ih]
    funext n
    cases n <;> simp only [cut] <;> grind

theorem cut_geom (x : K) : cut x (geom x) = push x (unitSeries K) := by
  funext n
  match n with
  | 0 => rfl
  | 1 => simp only [push,cut,geom,unitSeries]; grind
  | n+2 =>
    simp only [push,cut,geom,unitSeries]
    rw [Semiring.pow_succ x (n+1)]
    grind

theorem logDerivative (l : List K) :
    act l (powerSum l) = fun n => -euler (act l (unitSeries K)) n := by
  induction l with
  | nil =>
    funext n
    cases n <;> simp only [act,powerSum,euler,unitSeries] <;> grind
  | cons x l ih =>
    have step : act (x::l) (geom x) = push x (act l (unitSeries K)) := by
      rw [act, ← act_cut, cut_geom, act_push]
    change act (x::l) (fun i => geom x i + powerSum l i) = _
    rw [act_add, step]
    simp only [act,ih]
    funext n
    cases n with
    | zero => simp only [push,cut,euler]; grind
    | succ n => simp only [push,cut,euler]; grind

theorem coefficients (l : List K) (b : K) (v : Nat → K)
    (eq : ∀ n, act l v n = b * euler (act l (unitSeries K)) n) :
    ∀ n, v n = -b * powerSum l n := by
  have h : v = fun n => -b * powerSum l n := by
    apply act_cancel l
    rw [act_mul, logDerivative]
    funext n
    rw [eq]
    grind
  exact fun n => congrFun h n

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem powerSum_pos (x : K) (l : List K) (h : ∀ a ∈ x::l, 0 < a) (n : Nat) :
    0 < powerSum (x::l) (n+1) := by
  have positive : ∀ y : K, 0 < y → 0 < y^(n+1) := by
    intro y hy
    induction n with
    | zero => rw [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]; exact hy
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih hy
  induction l generalizing x with
  | nil =>
    have h1 := positive x (h x (by simp))
    simp only [powerSum,geom]
    grind
  | cons a l ih =>
    have h1 := positive x (h x (by simp))
    have h2 := ih a (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change 0 < x^(n+1) + powerSum (a::l) (n+1)
    grind

theorem no_missing_coefficient (x : K) (l : List K) (b : K) (v : Nat → K)
    (nonzero : b ≠ 0) (pos : ∀ y ∈ x::l, 0 < y)
    (eq : ∀ n, act (x::l) v n = b * euler (act (x::l) (unitSeries K)) n)
    (n : Nat) : v (n+1) ≠ 0 := by
  rw [coefficients _ b v eq]
  have good := powerSum_pos x l pos n
  intro h
  rcases Field.of_mul_eq_zero h with h1|h2 <;> grind

#print axioms logDerivative
#print axioms coefficients
#print axioms no_missing_coefficient
end MovingZeros
