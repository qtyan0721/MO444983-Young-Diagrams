import RadiusBound
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

namespace CompactAudit
open Finset Filter Topology

/- The same cluster functional has TWO discrete evaluations. At index 0
the scale is A/n; at 1/2 the scale is A. Both tend to zero. -/
theorem two_zeros (C : ℝ → ℝ) (r : ℝ) (hr : r ≠ 0)
    (a b f g : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hb : ∀ n, 0 < b n) (hba : ∀ n, b n ≤ a n)
    (ha0 : Tendsto a atTop (𝓝 0))
    (hf : Tendsto f atTop (𝓝 (C 0)))
    (hg : Tendsto g atTop (𝓝 (r*C (1/2))))
    (zf : ∀ n, b n*f n = 0 ∨ 1 ≤ 2*|b n*f n|)
    (zg : ∀ n, a n*g n = 0 ∨ 1 ≤ 2*|a n*g n|) :
    C 0 = 0 ∧ C (1/2) = 0 := by
  have hb0 : Tendsto b atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha0
      (fun n => (hb n).le) hba
  exact ⟨RadiusBound.lattice_limit hb hb0 zf hf,
    (mul_eq_zero.mp (RadiusBound.lattice_limit ha ha0 zg hg)).resolve_left hr⟩

/- Each unordered pair is counted twice on the left, with the second
diagonal copy provided separately. -/
def cost (a b : ℕ) : ℕ := max 1 (max (a-1) (b-1))

theorem double_cost {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (pos : ∀ i ∈ s, 1 ≤ m i) :
    (∑ i ∈ s, ∑ j ∈ s, cost (m i) (m j)) + (∑ i ∈ s, cost (m i) (m i))
    ≤ (∑ i ∈ s, m i) * ((∑ i ∈ s, m i)+1) := by
  rw [Nat.mul_add, Nat.mul_one, sum_mul]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro i hi
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have ha := pos i hi
    have hb := pos j hj
    have h1 : m i ≤ m i * m j := Nat.le_mul_of_pos_right _ hb
    have h2 : m j ≤ m i * m j := Nat.le_mul_of_pos_left _ ha
    unfold cost
    omega
  · apply sum_le_sum
    intro i hi
    have := pos i hi
    unfold cost
    omega

/-- Grouping equal products is harmless: a maximal base times the maximal
nonzero argument has a single contributing pair. Only those rows are used. -/
theorem remove_products (s : Finset ℝ) (a : ℝ) (ha : a ∈ s)
    (top : ∀ x ∈ s, x ≤ a) (pos : ∀ y ∈ s, 0 < y)
    (w : ℝ → ℝ → ℝ) (nw : ∀ z ∈ s, w a z ≠ 0)
    (F : ℝ → ℝ)
    (eq : ∀ z ∈ s, (∑ y ∈ s, ∑ x ∈ s,
        if x*y = a*z then w x y * F y else 0) = 0) :
    ∀ z ∈ s, F z = 0 := by
  classical
  intro z hz
  by_contra hn
  let t := s.filter fun y => F y ≠ 0
  have ht : t.Nonempty := ⟨z,mem_filter.mpr ⟨hz,hn⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image t id ht
  obtain ⟨vs,vn⟩ := mem_filter.mp hv
  have h := eq v vs
  rw [sum_eq_single_of_mem v vs] at h
  · rw [sum_eq_single_of_mem a ha] at h
    · simp only [if_true] at h
      exact (mul_ne_zero (nw v vs) vn) h
    · intro x _ ne
      have hne : x*v ≠ a*v := fun e => ne (mul_right_cancel₀ (pos v vs).ne' e)
      simp [hne]
  · intro y hy ne
    apply sum_eq_zero
    intro x hx
    by_cases h0 : F y = 0
    · simp [h0]
    have hle : y ≤ v := hmax y (mem_filter.mpr ⟨hy,h0⟩)
    have hh : x*y < a*v :=
      (mul_le_mul_of_nonneg_right (top x hx) (pos y hy).le).trans_lt
        (mul_lt_mul_of_pos_left (lt_of_le_of_ne hle ne) (pos a ha))
    simp [hh.ne]

/-- h zero nodes, M positive nodes counted with multiplicity. -/
theorem budget (L h M J : ℕ) (hl : 3 ≤ L) (hh : 2 ≤ h)
    (hm : 1 ≤ M) (e : L = M+h) (j : 2*J = L*L+3*L-6) :
    let b := 2*L-2
    b-h+1-(M-1) = L ∧ b+L-1 ≤ J ∧
    M*(M+1) ≤ 2*(J+1-(b+h)-(M-1)) ∧
    2*h-2 ≤ J ∧ M ≤ J+1-(2*h-1) ∧ 4*J+2 = 2*L*L+6*L-10 := by
  have mult : 3*L ≤ L*L := Nat.mul_le_mul_right _ hl
  have l1 : (L-1)*L + L = L*L := by rw [← Nat.succ_mul, show (L-1).succ = L by omega]
  have l2 : (L-2)*(L-1)+2*(L-1) = (L-1)*L := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2≤L), Nat.mul_comm]
  have sq := Nat.mul_le_mul (show M ≤ L-2 by omega) (show M+1 ≤ L-1 by omega)
  rw [Nat.mul_assoc 2 L L]
  dsimp
  omega

/- For each radius the signed orientation sum s and the difference
of occupation counts u have the same parity. In particular |s|=1
forces |u|=1, and |s|=2 forces u=0. -/
theorem incidence (a b c d : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    let s := a-b+c-d
    let u := a+b-c-d
    (-2 ≤ s ∧ s ≤ 2) ∧ ((s = 1 ∨ s = -1) → (u=1 ∨ u= -1)) ∧
      ((s=2 ∨ s= -2) → u=0) := by
  dsimp
  omega

def Admissible (s u : ℤ) : Prop :=
  (-2 ≤ s ∧ s ≤ 2) ∧ ((s = 1 ∨ s = -1) → (u=1 ∨ u= -1)) ∧
      ((s=2 ∨ s= -2) → u=0)

/-- Scaled radii a,b,c are ordered and positive. The three exact
cluster identities rule out a nonzero orientation vector. -/
theorem three (a b c x y z u v w : ℤ) (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hx : Admissible x u) (hy : Admissible y v) (hz : Admissible z w)
    (h0 : x+y+z=0) (h1 : x*a+y*b+z*c=0) (h2 : u*a+v*b+w*c=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  unfold Admissible at *
  have e : x*(b-a) = z*(c-b) := by
    linear_combination b*h0 - h1
  have ss : (x=0 ∧ z=0) ∨ (x=1 ∧ z=1) ∨ (x= -1 ∧ z= -1) := by
    have hp : 0 < b-a := by omega
    have hq : 0 < c-b := by omega
    have hp' : 0 < x ↔ 0 < z := by
      rw [← mul_pos_iff_of_pos_right hp, e, mul_pos_iff_of_pos_right hq]
    have hz' : x = 0 ↔ z = 0 := by
      have h : x * (b-a) = 0 ↔ z * (c-b) = 0 := by rw [e]
      simpa only [mul_eq_zero, hp.ne', hq.ne', or_false] using h
    omega
  rcases ss with h|h|h
  · omega
  all_goals
    have hv : v=0 := by omega
    have hu : u=1 ∨ u= -1 := by omega
    have hw : w=1 ∨ w= -1 := by omega
    rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;> rw [hv] at h2 <;> omega

theorem linear_budget (L h M q : ℕ) (hl : 3 ≤ L) (hh : 2 ≤ h) (hm : 1 ≤ M)
    (e : L = M+h) (hq : q ≤ M) :
    let J := 4*L-6
    let b := 2*L-2
    b-h+1-(M-1) = L ∧ b+L-1 ≤ J ∧ q ≤ J+1-(b+h)-(M-1) ∧
    2*h-2 ≤ J ∧ M ≤ J+1-(2*h-1) ∧ 4*J+2 = 16*L-22 := by
  dsimp
  omega

#print axioms two_zeros
#print axioms remove_products
#print axioms double_cost
#print axioms budget
#print axioms incidence
#print axioms three
#print axioms linear_budget
end CompactAudit

namespace CompactAudit
/-- A singleton support cannot be the finite side. -/
theorem singleton (t H : ℕ → ℝ) (J : ℕ) (ht : t 1 = 0)
    (hp : ∀ j, 0 < H j)
    (eq : ∀ j, 1 ≤ j → j+1 ≤ J → H (j+1)*t j = t (j+1)*H j)
    (j : ℕ) (hj : 1 ≤ j) (hle : j ≤ J) : t j = 0 := by
  induction j, hj using Nat.le_induction with
  | base => exact ht
  | succ j hj ih =>
    have e := eq j hj hle
    rw [ih (by omega),mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (hp j).ne'

/-- q distinct positive nodes, M total multiplicity, e total
excess degrees of the active nodes after dividing the residual by j. -/
theorem active_cost (M q e : ℕ) (hq : q+3 ≤ M) (he : e+q+1 ≤ M) :
    q*(q+1) + 2*q*e + M + 6 ≤ M*M := by
  have h1 := Nat.mul_le_mul_left (2*q) he
  have h3 : 6+(M-q) ≤ (M-q)*(M-q) := by
    have h4 := Nat.mul_le_mul_left (M-q) (show 3 ≤ M-q by omega)
    omega
  have h4 : M*M + q*q = (M-q)*(M-q) + 2*q*M := by
    have eq : M = (M-q)+q := by omega
    generalize M-q = k at eq ⊢
    rw [eq]
    ring
  rw [Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one, Nat.mul_assoc 2 q q, Nat.mul_assoc 2 q M] at h1
  rw [Nat.mul_assoc 2 q M] at h4
  omega

theorem short_budget (L h M J : ℕ) (hh : 3 ≤ h) (hm : 1 ≤ M)
    (e : L = M+h) (jl : 4*L ≤ J+7) (jq : L*L ≤ 2*J+L+2) :
    let b := 2*L-2
    b-h+1-(M-1) = L ∧ b+L-1 ≤ J ∧
    M*M ≤ 2*(J+1-(b+h)-(M-1)) + M + 6 ∧
    M ≤ J+1-(b+h)-(M-1) ∧
    2*h-2 ≤ J ∧ M ≤ J+1-(2*h-1) := by
  have sq := Nat.mul_le_mul (show M ≤ L-3 by omega) (show M-1 ≤ L-4 by omega)
  have e1 : (L-3)*(L-4)+3*(L-4)+L*4 = L*L := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 3≤L), ← Nat.mul_add,
      Nat.sub_add_cancel (by omega : 4≤L)]
  have e2 : M*(M-1)+M = M*M := by
    rw [← Nat.mul_succ,show (M-1).succ = M by omega]
  dsimp
  omega

#print axioms singleton
#print axioms active_cost
#print axioms short_budget
end CompactAudit
