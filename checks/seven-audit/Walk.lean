import Eight
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Minimal
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic

-- Adapted from @Deldor14 and @masmt555, source via LTS Wiki:
-- https://github.com/lefttosolve2/open-math-agents/blob/480e34a961df7ee8993225c085269984c9dba557/reductions/mo-444983.R1.H3.R1.lean
namespace Ribbon.Bridge
open Finset YoungDiagram

private local instance diagramEq : DecidableEq YoungDiagram := fun x y =>
  decidable_of_iff (x.cells=y.cells) YoungDiagram.ext_iff.symm
private local instance diagramLE : DecidableLE YoungDiagram := fun x y =>
  inferInstanceAs (Decidable (x.cells ⊆ y.cells))

private def Closed (s : Finset (ℕ×ℕ)) : Prop :=
  ∀ p ∈ s, ∀ i ∈ range (p.1+1), ∀ j ∈ range (p.2+1), (i,j) ∈ s
private instance (s : Finset (ℕ×ℕ)) : Decidable (Closed s) := by unfold Closed; infer_instance

private lemma closed_iff (s : Finset (ℕ×ℕ)) : Closed s ↔ IsLowerSet (s : Set (ℕ×ℕ)) := by
  constructor
  · intro h q p le hq
    exact h q hq p.1 (mem_range.mpr (Nat.lt_succ_of_le le.1)) p.2 (mem_range.mpr (Nat.lt_succ_of_le le.2))
  · intro h p hp i hi j hj
    exact h (show (i,j) ≤ p from ⟨Nat.le_of_lt_succ (mem_range.mp hi),Nat.le_of_lt_succ (mem_range.mp hj)⟩) hp

private def pack (s : Finset (ℕ×ℕ)) : YoungDiagram :=
  if h : Closed s then ⟨s,(closed_iff _).mp h⟩ else ⊥

private lemma pack_cells (D : YoungDiagram) : pack D.cells = D := by
  simp [pack,(closed_iff D.cells).mpr D.isLowerSet]

def down (D : YoungDiagram) : Finset YoungDiagram :=
  (D.cells.image (fun z => pack (D.cells.erase z))).filter
    (fun E => E ≤ D ∧ D.cells.card = E.cells.card+1)

lemma mem_down {D E : YoungDiagram} : E ∈ down D ↔ E ≤ D ∧ D.cells.card = E.cells.card+1 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun ⟨le,sz⟩ => mem_filter.mpr ⟨?_,le,sz⟩⟩
  have one : (D.cells \ E.cells).card = 1 := by
    rw [card_sdiff_of_subset le,sz]; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have hm := mem_sdiff.mp (show z ∈ D.cells \ E.cells by rw [hz]; simp)
  have erase : D.cells.erase z = E.cells := by
    ext x; rw [mem_erase]
    constructor
    · rintro ⟨ne,hx⟩; by_contra absent
      exact ne (mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨hx,absent⟩))
    · intro hx; exact ⟨fun e => hm.2 (e ▸ hx),le hx⟩
  exact mem_image.mpr ⟨z,hm.1,by rw [erase,pack_cells]⟩

private lemma step_towards {D F : YoungDiagram} (le : F ≤ D) (ne : F ≠ D) :
    ∃ E ∈ down D, F ≤ E := by
  classical
  have diff : (D.cells \ F.cells).Nonempty := by
    by_contra! h
    exact ne (YoungDiagram.ext ((Finset.Subset.antisymm le (sdiff_eq_empty_iff_subset.mp h))))
  obtain ⟨z,hz,maximal⟩ := (D.cells \ F.cells).exists_maximal diff
  have hm := mem_sdiff.mp hz
  have valid : IsLowerSet (D.cells.erase z : Set (ℕ×ℕ)) := by
    intro y x lexy hy
    obtain ⟨yne,yd⟩ := mem_erase.mp hy
    refine mem_erase.mpr ⟨?_,D.isLowerSet lexy yd⟩
    rintro rfl
    have yf : y ∉ F := fun m => hm.2 (F.isLowerSet lexy m)
    exact yne (le_antisymm (maximal (mem_sdiff.mpr ⟨yd,yf⟩) lexy) lexy)
  let E : YoungDiagram := ⟨_,valid⟩
  refine ⟨E,mem_down.mpr ⟨erase_subset ..,?_⟩,fun x hx => mem_erase.mpr ⟨fun eq => hm.2 (eq ▸ hx),le hx⟩⟩
  change _ = (D.cells.erase z).card+1
  rw [card_erase_of_mem hm.1]; have := card_pos.mpr ⟨z,hm.1⟩; omega

variable {α : Type*}

private def Walk (u : α → Finset α) (x : α) (k : ℕ) :=
  {c : Fin (k+1) → α // c 0=x ∧ ∀ i : Fin k, c i.succ ∈ u (c i.castSucc)}

private def decompose (u : α → Finset α) (x : α) (k : ℕ) :
    Walk u x (k+1) ≃ (y : ↥(u x)) × Walk u y.val k where
  toFun c := ⟨⟨c.val (Fin.succ 0), by
      have h := c.property.2 0
      simpa [c.property.1] using h⟩,
    ⟨Fin.tail c.val, rfl, fun i => c.property.2 i.succ⟩⟩
  invFun z := ⟨Fin.cons x z.2.val, Fin.cons_zero .., by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change z.2.val 0 ∈ u x
      rw [z.2.property.1]; exact z.1.property
    · exact z.2.property.2 j⟩
  left_inv c := by
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact c.property.1.symm
    · rfl
  right_inv z := by
    rcases z with ⟨⟨y,hy⟩,⟨c,hyc,hc⟩⟩
    change c 0 = y at hyc
    subst y
    rfl

private def nilEquiv (u : α → Finset α) (x : α) : Walk u x 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ => x, rfl, Fin.elim0⟩
  left_inv c := by
    apply Subtype.ext; funext i; fin_cases i; exact c.property.1.symm
  right_inv _ := rfl

private def walks (u : α → Finset α) : ℕ → α → ℕ
  | 0, _ => 1
  | k+1, x => ∑ y ∈ u x, walks u k y

private theorem finite_walk (u : α → Finset α) (k : ℕ) (x : α) : Finite (Walk u x k) := by
  induction k generalizing x with
  | zero => exact Finite.of_equiv Unit (nilEquiv u x).symm
  | succ k ih =>
    let _ (y : ↥(u x)) : Finite (Walk u y.val k) := ih _
    exact Finite.of_equiv _ (decompose u x k).symm

private theorem count (u : α → Finset α) (k : ℕ) (x : α) : Nat.card (Walk u x k)=walks u k x := by
  classical
  induction k generalizing x with
  | zero => rw [Nat.card_congr (nilEquiv u x)]; simp [walks]
  | succ k ih =>
    let _ (y : ↥(u x)) : Finite (Walk u y.val k) := finite_walk u k _
    rw [Nat.card_congr (decompose u x k), Nat.card_sigma]
    simp only [ih, walks, Finset.sum_coe_sort]

private lemma census_eq (D : YoungDiagram) (k : ℕ) : g D k = walks down k D := by
  rw [←count]
  unfold g Walk
  rw [← Nat.card_coe_set_eq]
  simp only [mem_down]
  rfl

lemma zero (D : YoungDiagram) : g D 0 = 1 := by rw [census_eq, walks]
lemma step (D : YoungDiagram) (k : ℕ) : g D (k+1) = ∑ E ∈ down D, g E k := by
  simp only [census_eq, walks]
lemma pos (D : YoungDiagram) (k : ℕ) (h : k ≤ D.cells.card) : 0 < g D k := by
  induction k generalizing D with
  | zero => rw [zero]; decide
  | succ k ih =>
    obtain ⟨E,hE,_⟩ := step_towards (D := D) (F := ⊥) bot_le (by rintro rfl; simp at h)
    rw [step]
    exact lt_of_lt_of_le (ih E (by have := (mem_down.mp hE).2; omega))
      (single_le_sum (f := fun A => g A k) (fun _ _ => Nat.zero_le _) hE)
end Ribbon.Bridge
