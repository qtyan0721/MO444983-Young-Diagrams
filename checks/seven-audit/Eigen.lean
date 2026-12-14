import Walk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

namespace Ribbon.Bridge
open Finset
noncomputable def mass (P : YoungDiagram → ℚ) (D : YoungDiagram) : ℚ :=
  g D D.cells.card * P D

/-- Local equations above rank k. No division, no choice of normalization below k. -/
def Local (k : ℕ) (P : YoungDiagram → ℚ) : Prop :=
  ∀ j D, D.cells.card = k+j+1 →
    ((j:ℚ)+1) * mass P D = ((D.cells.card : ℚ)) * ∑ E ∈ down D, mass P E

def Boundary (k : ℕ) (P : YoungDiagram → ℚ) : Prop :=
  ∀ D, D.cells.card = k → mass P D = k.factorial

theorem bridge {k : ℕ} {P : YoungDiagram → ℚ} (loc : Local k P) (bd : Boundary k P)
    (j : ℕ) (D : YoungDiagram) (size : D.cells.card = k+j) :
    (j.factorial : ℚ) * mass P D = (D.cells.card.factorial : ℚ) * g D j := by
  induction j generalizing D with
  | zero => simp [zero,bd D size,size]
  | succ j ih =>
    have eq : (j.factorial : ℚ) * (∑ E ∈ down D, mass P E) =
        ((k+j).factorial : ℚ) * g D (j+1) := by
      rw [step,Nat.cast_sum,mul_sum,mul_sum]
      refine sum_congr rfl fun E he => ?_
      have sz : E.cells.card=k+j := by have := (mem_down.mp he).2; omega
      simpa only [sz] using ih E sz
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm (↑j+1 : ℚ),mul_assoc,
      loc j D size, mul_left_comm,eq]
    rw [size,show k+j.succ=(k+j).succ by omega,Nat.factorial_succ,Nat.cast_mul,mul_assoc]

theorem same_value {k : ℕ} {P : YoungDiagram → ℚ} (loc : Local k P) (bd : Boundary k P)
    {D E : YoungDiagram} (h : Same D E) (hk : k ≤ D.cells.card) : P D = P E := by
  let j := D.cells.card-k
  have a : D.cells.card=k+j := by unfold j; omega
  have b := h.1.symm.trans a
  have d := bridge loc bd j D a
  have e := bridge loc bd j E b
  have hj : j ≤ D.cells.card := Nat.sub_le ..
  have hn := h.1
  have top := h.2 D.cells.card le_rfl
  have p : (g D D.cells.card : ℚ) ≠ 0 := by exact_mod_cast (pos D _ le_rfl).ne'
  have q : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  unfold mass at d e
  rw [← hn, ← top, ← h.2 j hj] at e
  exact mul_left_cancel₀ p (mul_left_cancel₀ q (d.trans e.symm))

theorem area_U (D : YoungDiagram) : U D 1 = D.cells.card := by
  have one (z : ℕ × ℕ) : jump (content z) (1/2) 1 = 1 := by unfold jump; ring
  simp only [U,one]
  simp

def Cert (k : ℕ) (b : Seq → ℚ) := Local k (b ∘ U) ∧ Boundary k (b ∘ U)
def FiveCert := Cert 3 b3 ∧ Cert 4 b4 ∧ Cert 5 b5 ∧ Cert 7 b7 ∧ Cert 8 b8

theorem five {D E : YoungDiagram} (t : FiveCert) (h : Same D E)
    (sz : 8 ≤ D.cells.card) : FiveEqual (U D) (U E) := by
  obtain ⟨a,b,c,d,e⟩ := t
  exact ⟨by rw [area_U,area_U,h.1],same_value a.1 a.2 h (by omega),
    same_value b.1 b.2 h (by omega),same_value c.1 c.2 h (by omega),
    same_value d.1 d.2 h (by omega),same_value e.1 e.2 h sz⟩

theorem seven_gap (t : FiveCert) {D E F G : YoungDiagram} {l : ℕ} {a b : ℚ}
    (hl : 0 < l) (hf : Strip D F l a) (hg : Strip E G l b)
    (lo : Same D E) (hi : Same F G) (sz : 8 ≤ D.cells.card) :
    U D 7 = U E 7 ∧ U F 7 = U G 7 :=
  two_levels_eight hl hf hg (five t lo sz) (five t hi (sz.trans (card_le_card hf.1)))

#print axioms bridge
#print axioms same_value
#print axioms seven_gap
end Ribbon.Bridge
