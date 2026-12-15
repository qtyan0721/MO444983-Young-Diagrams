import Std

/- The algebraic part of the folded-content argument, for arbitrary degree.
   A factor is its constant term together with the coefficients after it. -/
namespace Fold
def ev (x : Int) : List Int → Int
  | [] => 0
  | a :: s => a + x * ev x s

def val (x : Int) (p : Int × List Int) := p.1 + x * ev x p.2

def product (x : Int) : List (Int × List Int) → Int
  | [] => 1
  | p :: ps => val x p * product x ps

theorem at_zero (ps : List (Int × List Int)) :
    product 0 ps = (ps.map Prod.fst).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [product, val, ih]

theorem tail (x : Int) (ps : List (Int × List Int)) :
    ∃ b : Int, product x ps = product 0 ps + x*b := by
  induction ps with
  | nil => exact ⟨0,by simp [product]⟩
  | cons p ps ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨p.1*b + ev x p.2 * product x ps, ?_⟩
    simp only [product, val]
    grind

-- A polynomial identity known only off zero suffices.
theorem extract (m : Nat) (a : Int) (s : List Int) (ps : List (Int × List Int))
    (q : Int × List Int)
    (h : ∀ x : Int, x ≠ 0 →
      x^m * (a + x * ev x s) = x^m * (product x ps * val x q)) :
    a = (ps.map Prod.fst).prod * q.1 := by
  let d := a - product 0 ps * q.1
  let x : Int := 3*d + 1
  have hx : x ≠ 0 := by unfold x; omega
  have he := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero hx) (h x hx)
  obtain ⟨b,hb⟩ := tail x ps
  have hd : x ∣ d := by
    refine ⟨b*q.1 + product x ps * ev x q.2 - ev x s, ?_⟩
    unfold d
    unfold val at he
    grind
  obtain ⟨k,hk⟩ := hd
  have hu : x * (1-3*k) = 1 := by
    have : x = 3*d+1 := rfl
    grind
  have un := Int.natAbs_mul x (1-3*k)
  rw [hu] at un
  have hle : x.natAbs ≤ 1 := Nat.le_of_dvd (by decide) ⟨_,un⟩
  have zero : d = 0 := by
    have : x = 3*d+1 := rfl
    omega
  rw [← at_zero]
  unfold d at zero
  omega

theorem moment (m : Nat) (a fact gap : Int) (s : List Int)
    (ps : List (Int × List Int)) (q : Int × List Int)
    (h : ∀ x : Int, x ≠ 0 →
      x^m * (a + x * ev x s) = x^m * (product x ps * val x q))
    (hc : 2*gap = fact*a) :
    fact * (ps.map Prod.fst).prod ∣ 2*gap := by
  exact ⟨q.1,by rw [hc,extract m a s ps q h,Int.mul_assoc]⟩

theorem adjacent (m : Nat) (a fact z : Int) (s : List Int)
    (ps : List (Int × List Int)) (q : Int × List Int)
    (h : ∀ x : Int, x ≠ 0 →
      x^m * (a + x * ev x s) = x^m * ((x+4)*product x ps * val x q))
    (hc : 4*z = fact*a) :
    fact * (ps.map Prod.fst).prod ∣ z := by
  have h' : a = 4 * (ps.map Prod.fst).prod * q.1 := by
    have e := extract m a s ((4,[1])::ps) q (by
      intro x hx
      simpa [product,val,ev,Int.add_comm] using h x hx)
    simpa using e
  refine ⟨q.1, ?_⟩
  grind

-- row i is one cyclic coefficient after multiplication by (t-1)^i.
-- The recurrence begins at i=1, never at 0.
def lin (row : Nat → Int) (i : Nat) : List Int → Int
  | [] => 0
  | c :: cs => c * row i + lin row (i+1) cs

theorem lin_dvd (row : Nat → Int) (d : Int) (cs : List Int) (i : Nat)
    (h : ∀ j, i ≤ j → d ∣ row j) : d ∣ lin row i cs := by
  induction cs generalizing i with
  | nil => exact ⟨0,by simp [lin]⟩
  | cons c cs ih =>
    rw [lin]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (h i (by omega)))
      (ih (i+1) (fun j hj => h j (by omega)))

theorem lift (row : Nat → Int) (b : Int) (w : Nat) (cs : List Int)
    (recurrence : ∀ i, 1 ≤ i → row (i+w) = b * lin row i cs)
    (k i : Nat) (hi : 1+k*w ≤ i) : b^k ∣ row i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at hi
    let j := i-w
    have hj : 1+k*w ≤ j := by unfold j; omega
    have e : row i = b * lin row j cs := by
      have hh := recurrence j (by omega)
      rwa [show j+w=i by unfold j; omega] at hh
    rw [e, Int.pow_succ, Int.mul_comm (b^k)]
    exact Int.mul_dvd_mul (Int.dvd_refl b) (lin_dvd row _ cs j
      (fun l hl => ih l (by omega)))

theorem force (row : Nat → Int) (b : Int) (w : Nat) (cs : List Int)
    (recurrence : ∀ i, 1 ≤ i → row (i+w) = b * lin row i cs)
    (k i : Nat) (hi : 1+k*w ≤ i)
    (small : (row i).natAbs < (b^k).natAbs) : row i = 0 := by
  have h := Int.natAbs_dvd_natAbs.mpr (lift row b w cs recurrence k i hi)
  by_cases hz : row i = 0
  · exact hz
  · have := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h
    omega

#print axioms adjacent
#print axioms moment
#print axioms lift
#print axioms force
end Fold
