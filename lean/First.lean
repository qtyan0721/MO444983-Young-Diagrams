import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
namespace FirstSupport
def value (a : ℕ → ℤ) (l : List ℕ) : ℤ := (l.map a).prod

theorem pick (a b : ℕ → ℤ) (l : List ℕ) (hd : value a l ≠ value b l) :
    ∃ i ∈ l, a i ≠ b i := by
  by_contra h
  apply hd
  unfold value
  congr 1
  apply List.map_congr_left
  intro i hi
  by_contra hn
  exact h ⟨i,hi,hn⟩

theorem nz (a b : ℕ → ℤ) (l : List ℕ) (hd : value a l ≠ value b l)
    (i : ℕ) (hi : i ∈ l) : a i ≠ 0 ∨ b i ≠ 0 := by
  by_contra! h
  apply hd
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hi
  simp [value,h.1,h.2]

theorem mass (l : List ℕ) (hl : ∀ i ∈ l, 2 ≤ i) :
    l.sum = 0 → l = [] := by
  cases l with
  | nil => simp
  | cons a t =>
    have h := hl a (by simp)
    rw [List.sum_cons]
    omega

-- The list represents a permutation of even sign. After removing
-- any even cycle at least one other even cycle remains.
theorem first (a b : ℕ → ℤ) (l : List ℕ) (r q t : ℕ)
    (hl : ∀ i ∈ l, 2 ≤ i)
    (hp : ∀ i u v, l=u++i::v → i%2=0 → ∃ j ∈ u++v, j%2=0)
    (hr : ∀ i ∈ l, i%2=0 → (a i ≠ 0 ∨ b i ≠ 0) → r ≤ i)
    (hq : ∀ i ∈ l, i%2=0 → a i ≠ b i → q ≤ i)
    (ht : ∀ i ∈ l, i%2≠0 → a i ≠ b i → t ≤ i)
    (hs : l.sum ≤ min t (r+q)) (hd : value a l ≠ value b l) :
    (l=[t] ∧ l.sum=t) ∨ ((l=[q,r] ∨ l=[r,q]) ∧ l.sum=r+q) := by
  obtain ⟨i,hi,hne⟩ := pick a b l hd
  obtain ⟨u,v,e⟩ := List.append_of_mem hi
  have he : l.sum = i+(u++v).sum := by rw [e]; simp only [List.sum_append,List.sum_cons];omega
  have sub : ∀ j ∈ u++v, j ∈ l := by
    rw [e];simp only [List.mem_append,List.mem_cons];grind
  by_cases h : i%2=0
  · right
    have qi := hq i hi h hne
    obtain ⟨j,hj,hj'⟩ := hp i u v e h
    have rj := hr j (sub j hj) hj' (nz a b l hd j (sub j hj))
    obtain ⟨s,w,ew⟩ := List.append_of_mem hj
    have hv : (u++v).sum = j+(s++w).sum := by
      rw [ew];simp only [List.sum_append,List.sum_cons];omega
    have hz : s++w=[] := by
      apply mass _ _ (by omega)
      intro k hk
      apply hl k
      apply sub
      rw [ew]
      simp only [List.mem_append,List.mem_cons] at hk ⊢
      grind
    have hh : u++v=[r] := by
      have jr : j=r := by omega
      simp at hz
      simp [ew,hz.1,hz.2,jr]
    refine ⟨?_,by omega⟩
    have iq : i=q := by omega
    cases u with
    | nil => simp at hh; simp [e,hh,iq]
    | cons a l =>
      simp at hh
      simp [e,iq,hh.1,hh.2.1,hh.2.2]
  · left
    have ti := ht i hi h hne
    have hv := mass (u++v) (fun k hk => hl k (sub k hk)) (by omega)
    have it : i=t := by omega
    simp at hv
    simp [e,hv.1,hv.2,it]
#print axioms first
end FirstSupport
