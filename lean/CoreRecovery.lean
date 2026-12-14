import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Reading core sizes from the deletion census (MO 444983)

Supplementary proof for the Left to Solve work on mo-444983.R1.H3.R1.H2.
The input is the exact chain count from the merged reduction #249602.
No hook-length or shifted Schur formula is assumed. The proof constructs
integral alternant quotients, proves the chain identity by a lowering
recurrence, and reads the top nonvanishing coefficient at a packed abacus.
The two-runner specialization recovers the entire core as a YoungDiagram.
This does not prove reconstruction of the entire diagram.

Research direction and submission: @qtyan0721. Proof developed with Codex (GPT-6).
The finite-walk helpers credit @Deldor14 and @masmt555 below.
-/

noncomputable section
namespace Core
open Finset Matrix MvPolynomial YoungDiagram

section Integral
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℕ
abbrev R (n : ℕ) := MvPolynomial (Fin n) ℤ
def merge (i j : Fin n) (k : Fin n) : R n := if k = j then X i else X k

lemma factor (i j : Fin n) (P : R n) :
    X j - X i ∣ P - aeval (merge i j) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq]; simp
  | add a b ha hb =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X a k ha =>
    rw [map_mul,aeval_X]
    have hh : (X j-X i : R n) ∣ X k - merge i j k := by
      by_cases h : k = j
      · simp [merge,h]
      · simp [merge,h]
    convert dvd_add (dvd_mul_of_dvd_left ha (X k))
      (dvd_mul_of_dvd_right hh (aeval (merge i j) a)) using 1
    all_goals ring

lemma separate {i j a b : Fin n} (ij : i < j) (ab : a < b) (ne : i ≠ a ∨ j ≠ b) :
    merge i j b - merge i j a ≠ 0 := by
  unfold merge
  split_ifs <;> simp only [sub_ne_zero,Ne, X_injective.eq_iff] <;> omega

lemma divide (s : Finset ((_ : Fin n) × Fin n)) (P : R n)
    (hs : ∀ a ∈ s, a.1 < a.2)
    (h : ∀ a ∈ s, aeval (merge a.1 a.2) P = 0) :
    (∏ a ∈ s, (X a.2 - X a.1)) ∣ P := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    have dv := factor a.1 a.2 P
    rw [h a (mem_insert_self ..),sub_zero] at dv
    obtain ⟨Q,rfl⟩ := dv
    rw [prod_insert ha]
    apply mul_dvd_mul_left
    apply ih Q (fun b hb => hs b (mem_insert_of_mem hb))
    intro b hb
    have e := h b (mem_insert_of_mem hb)
    rw [map_mul,map_sub,aeval_X,aeval_X] at e
    apply (mul_eq_zero.mp e).resolve_left
    apply separate (hs b (mem_insert_of_mem hb)) (hs a (mem_insert_self ..))
    by_contra! hn
    rcases a with ⟨u,v⟩
    rcases b with ⟨w,z⟩
    simp only at hn
    exact ha (by rw [← hn.1,← hn.2]; exact hb)

def fall {S : Type} [CommRing S] (a : S) (m : ℕ) := ∏ i ∈ range m, (a-i)
def alt {S : Type} [CommRing S] (x : Fin n → S) (y : Vec n) :=
  (Matrix.of (fun i j => fall (x i) (y j))).det
def V {S : Type} [CommRing S] (x : Fin n → S) := (vandermonde x).det

lemma map_alt {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    (x : Fin n → S) (y : Vec n) : f (alt x y) = alt (f ∘ x) y := by
  unfold alt
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [fall]

lemma map_V {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    (x : Fin n → S) : f (V x) = V (f ∘ x) := by
  simp [V,det_vandermonde]

lemma integral (y : Vec n) : V (X : Fin n → R n) ∣ alt X y := by
  rw [V,det_vandermonde,prod_sigma']
  apply divide
  · intro a ha
    exact mem_Ioi.mp (mem_sigma.mp ha).2
  intro a ha
  have lt := mem_Ioi.mp (mem_sigma.mp ha).2
  change (aeval (merge a.1 a.2)).toRingHom (alt X y) = 0
  rw [map_alt]
  apply det_zero_of_row_eq lt.ne
  funext k
  simp [merge,lt.ne]

def Q (y : Vec n) := Classical.choose (integral y)
def v (x : Vec n) : Fin n → ℤ := fun i => (x i : ℤ)
def score (x y : Vec n) : ℤ := eval (v x) (Q y)
lemma score_spec (x y : Vec n) : alt (v x) y = V (v x) * score x y := by
  have h : alt (X : Fin n → R n) y = V X * Q y := Classical.choose_spec (integral y)
  have e := congrArg (eval (v x)) h
  rw [map_alt,map_mul,map_V,show eval (v x) ∘ X = v x by ext; simp] at e
  exact e

lemma score_mod {p : ℕ} (x z y : Vec n) (h : ∀ i, (x i : ZMod p) = z i) :
    (score x y : ZMod p) = score z y := by
  unfold score
  generalize Q y = P
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha,hb]
  | mul_X a i ha => simp [ha,v,h]
end Integral

section Euler
variable {n : ℕ}
def mass (x : Vec n) := ∑ i, x i
def dec (x : Vec n) (i : Fin n) := Function.update x i (x i - 1)
def F (x y : Vec n) := alt (v x) y
lemma ff (x m : ℕ) : fall (x:ℤ) m = x.descFactorial m := by
  induction m with
  | zero => simp [fall]
  | succ m ih =>
    unfold fall at *
    rw [prod_range_succ,ih,Nat.descFactorial_succ]
    by_cases h : m ≤ x
    · rw [Nat.cast_mul,Nat.cast_sub h,mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

lemma shift (a b : ℕ) : (a:ℤ)*fall ((↑(a-1:ℕ)):ℤ) b = (a-b:ℤ)*fall (a:ℤ) b := by
  rw [ff,ff]
  cases a with
  | zero => cases b <;> simp
  | succ a =>
    rw [Nat.succ_sub_one, ← Nat.cast_mul, ← Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    by_cases h : b ≤ a+1
    · rw [Nat.cast_mul,Nat.cast_sub h]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

def term (x y : Vec n) (σ : Equiv.Perm (Fin n)) :=
  (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℤ) * ∏ i, fall (v x (σ i)) (y i)

lemma term_step (x y : Vec n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (x (σ i):ℤ)*term (dec x (σ i)) y σ =
      ((x (σ i):ℤ)-y i)*term x y σ := by
  unfold term
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
    (fun j => fall (v x (σ j)) (y j)) (mem_univ i)]
  have eq : (∏ j ∈ univ.erase i, fall (v (dec x (σ i)) (σ j)) (y j)) =
      ∏ j ∈ univ.erase i, fall (v x (σ j)) (y j) := by
    apply prod_congr rfl
    intro j hj
    simp [v,dec, (mem_erase.mp hj).1]
  rw [eq]
  simp only [v,dec,Function.update_self]
  linear_combination ((Equiv.Perm.sign σ : ℤ) *
    ∏ j ∈ univ.erase i, fall (x (σ j):ℤ) (y j)) * shift (x (σ i)) (y i)

lemma euler (x y : Vec n) :
    (∑ i, (x i:ℤ) * F (dec x i) y) = ((mass x:ℤ)-mass y)*F x y := by
  have eq : ∀ z : Vec n, F z y = ∑ σ, term z y σ := by
    intro z
    simp [F,alt,det_apply',term]
  simp only [eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← Equiv.sum_comp σ (fun i => (x i:ℤ)*term (dec x i) y σ)]
  simp only [term_step, ← sum_mul, sum_sub_distrib, mass, Nat.cast_sum]
  rw [Equiv.sum_comp σ (fun i => (x i:ℤ))]

lemma collision (x y : Vec n) (h : ¬ Function.Injective x) : F x y = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,hij,ne⟩ := h
  apply det_zero_of_row_eq ne
  funext k
  simp [v,hij]

lemma F_nonzero (x y : Vec n) (h : F x y ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, y i ≤ x (σ i) := by
  by_contra! hn
  apply h
  rw [F,alt,det_apply']
  apply sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ := hn σ
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ i)
  simp [v,ff,Nat.descFactorial_eq_zero_iff_lt.mpr hi]

lemma diag (x y : Vec n) (hx : StrictMono x) (hy : StrictMono y)
    (he : mass x = mass y) (h : F x y ≠ 0) : y = x := by
  obtain ⟨σ,hs⟩ := F_nonzero x y h
  have eq := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => hs i)).mp
    (show ∑ i,y i = ∑ i,x (σ i) by rw [Equiv.sum_comp σ x]; exact he.symm)
  have hm : StrictMono σ := by
    intro i j hij
    have hh := hy hij
    rw [eq i (mem_univ _), eq j (mem_univ _)] at hh
    exact hx.lt_iff_lt.mp hh
  have H : ∀ i, σ i = i := by
    intro i
    have a := hm.id_le i
    have b : StrictMono σ.symm := by
      intro u w huw
      apply hm.lt_iff_lt.mp
      simpa
    exact le_antisymm (by simpa using b.id_le (σ i)) a
  funext i
  rw [eq i (mem_univ i), H]

def fac (x : Vec n) : ℤ := ∏ i, (x i).factorial
lemma diagonal (x : Vec n) (h : StrictMono x) : F x x = fac x := by
  unfold F alt
  rw [det_of_isLowerTriangular]
  · simp [fac,v,ff,Nat.descFactorial_self]
  · intro i j hij
    have hh : i < j := hij
    simp [v,ff,Nat.descFactorial_eq_zero_iff_lt.mpr (h hh)]

def base (n : ℕ) : Vec n := fun i => i.val
lemma fbase (x : Vec n) : F x (base n) = V (v x) := by
  let p : Fin n → Polynomial ℤ := fun j => ∏ k ∈ range j.val, (Polynomial.X - Polynomial.C (k:ℤ))
  have hm (j : Fin n) : (p j).Monic := by
    apply Polynomial.monic_prod_of_monic
    intro k _
    exact Polynomial.monic_X_sub_C _
  have hd (j : Fin n) : (p j).natDegree = j.val := by
    unfold p
    rw [Polynomial.natDegree_prod_of_monic]
    · simp only [Polynomial.natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
    intro k _
    exact Polynomial.monic_X_sub_C _
  rw [V,det_eval_matrixOfPolynomials_eq_det_vandermonde (v x) p hd hm]
  simp [p, F, alt,fall,base,Polynomial.eval_prod]
end Euler

section Paths
variable {n : ℕ}
open scoped Classical in
def layer (n m : ℕ) : Finset (Vec n) :=
  (Fintype.piFinset (fun _ => range (m+1))).filter (fun y => StrictMono y ∧ mass y = m)

lemma mem_layer {x : Vec n} {m : ℕ} : x ∈ layer n m ↔ StrictMono x ∧ mass x = m := by
  classical
  rw [layer,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_range.mpr
  rw [← h.2]
  exact Nat.lt_succ_of_le (single_le_sum (f := x) (fun i _ => Nat.zero_le _) (mem_univ i))

def obs (x : Vec n) (m : ℕ) := ∑ y ∈ layer n m, score x y
def numer (x : Vec n) (m : ℕ) := ∑ y ∈ layer n m, F x y
lemma split_num (x : Vec n) (m : ℕ) : numer x m = V (v x)*obs x m := by
  simp [numer, F, score_spec,obs,mul_sum]

lemma edge (x : Vec n) (hx : StrictMono x) : numer x (mass x) = fac x := by
  unfold numer
  rw [sum_eq_single x]
  · exact diagonal x hx
  · intro y hy ne
    exact by_contra fun h => ne (diag x y hx (mem_layer.mp hy).1 (mem_layer.mp hy).2.symm h)
  · exact fun h => (h (mem_layer.mpr ⟨hx,rfl⟩)).elim

lemma nz (x : Vec n) (hx : StrictMono x) : V (v x) ≠ 0 := by
  apply det_vandermonde_ne_zero_iff.mpr
  exact fun i j eq => hx.injective (by simpa [v] using eq)

lemma above (x : Vec n) (hx : StrictMono x) (m : ℕ) (lt : mass x < m) : obs x m = 0 := by
  apply sum_eq_zero
  intro y hy
  apply (mul_eq_zero.mp (show V (v x)*score x y = 0 from ?_)).resolve_left (nz _ hx)
  rw [← score_spec]
  by_contra h
  obtain ⟨σ,hs⟩ := F_nonzero x y h
  have hh : mass y ≤ mass x := by
    unfold mass
    rw [← Equiv.sum_comp σ x]
    exact sum_le_sum (fun i _ => hs i)
  exact lt.not_ge ((mem_layer.mp hy).2 ▸ hh)

def legal (x : Vec n) (i : Fin n) := 0 < x i ∧ Function.Injective (dec x i)
open scoped Classical in
def g : ℕ → Vec n → ℤ
  | 0, _ => 1
  | k+1, x => ∑ i, if legal x i then g k (dec x i) else 0

lemma less (x : Vec n) (hx : StrictMono x) (i : Fin n) (h : legal x i) :
    StrictMono (dec x i) := by
  intro a b hab
  have ne := h.2.ne hab.ne
  have lt := hx hab
  simp only [dec, Function.update_apply] at ne ⊢
  split_ifs at * <;> subst_vars <;> omega

lemma down_mass (x : Vec n) (i : Fin n) (h : 0 < x i) : mass x = mass (dec x i) + 1 := by
  have hh : ∑ j ∈ univ.erase i, dec x i j = ∑ j ∈ univ.erase i, x j :=
    sum_congr rfl (fun j hj => by simp [dec,(mem_erase.mp hj).1])
  unfold mass
  rw [← add_sum_erase _ x (mem_univ i),← add_sum_erase _ (dec x i) (mem_univ i),hh]
  simp only [dec,Function.update_self]
  omega

lemma down_fac (x : Vec n) (i : Fin n) (h : 0 < x i) : fac x = x i * fac (dec x i) := by
  let f := fun y : Vec n => fun j => ((y j).factorial:ℤ)
  have hh : ∏ j ∈ univ.erase i, f (dec x i) j = ∏ j ∈ univ.erase i, f x j :=
    prod_congr rfl (fun j hj => by simp [f,dec,(mem_erase.mp hj).1])
  change ∏ j, f x j = (x i:ℤ)*∏ j, f (dec x i) j
  rw [← mul_prod_erase _ (f x) (mem_univ i),← mul_prod_erase _ (f (dec x i)) (mem_univ i),hh,
    ← mul_assoc]
  congr 1
  simp only [f,dec,Function.update_self,← Nat.cast_mul]
  congr 1
  generalize x i = a at *
  cases a with
  | zero => omega
  | succ a => simp [Nat.factorial_succ]

lemma step (x : Vec n) (m k : ℕ) (h : mass x = m + k) :
    ∑ i, (x i:ℤ) * numer (dec x i) m = (k:ℤ)*numer x m := by
  simp only [numer,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [euler,h,(mem_layer.mp hy).2,Nat.cast_add,add_sub_cancel_left]

lemma skew (x : Vec n) (hx : StrictMono x) (m k : ℕ) (h : mass x = m + k) :
    (k.factorial:ℤ)*numer x m = fac x*g k x := by
  classical
  induction k generalizing x with
  | zero =>
    rw [Nat.add_zero] at h
    subst m
    simp [edge x hx,g]
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,mul_comm (↑(k+1):ℤ),mul_assoc,← step x m (k+1) h,
        g,mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hl : legal x i
    · rw [if_pos hl, mul_left_comm, ih _ (less _ hx _ hl) (by have := down_mass x i hl.1; omega),
          down_fac x i hl.1,mul_assoc]
    rw [if_neg hl,mul_zero]
    by_cases hi : 0 < x i
    · have hn : ¬ Function.Injective (dec x i) := fun e => hl ⟨hi,e⟩
      simp [numer,collision _ _ hn]
    · simp [show x i = 0 by omega]
end Paths

section Top
variable {n : ℕ}

lemma base_le (x : Vec n) (hx : StrictMono x) : ∀ i, base n i ≤ x i := by
  intro i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have ht := hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      unfold base at *
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih ht)

lemma ground (x : Vec n) : numer x (mass (base n)) = V (v x) := by
  have hb : StrictMono (base n) := fun _ _ h => h
  unfold numer
  rw [sum_eq_single (base n)]
  · exact fbase x
  · intro y hy ne
    have e := mem_layer.mp hy
    have eq := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => base_le y e.1 i)).mp e.2.symm
    exact (ne (funext (fun i => (eq i (mem_univ i)).symm))).elim
  · exact fun h => (h (mem_layer.mpr ⟨hb,rfl⟩)).elim

def area (x : Vec n) := mass x - mass (base n)
lemma area_eq (x : Vec n) (hx : StrictMono x) : mass x = mass (base n) + area x :=
  (Nat.add_sub_of_le (sum_le_sum (fun i _ => base_le x hx i))).symm

lemma scaled (x : Vec n) (hx : StrictMono x) (m k : ℕ) (h : mass x = m + k) :
    (k.factorial:ℤ) * obs x m * g (area x) x = (area x).factorial * g k x := by
  have h1 := skew x hx _ _ h
  have h2 := skew x hx _ _ (area_eq x hx)
  rw [ground] at h2
  rw [split_num] at h1
  apply mul_left_cancel₀ (nz x hx)
  calc
    _ = ((k.factorial:ℤ)*(V (v x)*obs x m))*g (area x) x := by ring
    _ = (fac x*g (area x) x)*g k x := by rw [h1]; ring
    _ = _ := by rw [← h2]; ring

lemma equal_obs (x z : Vec n) (hx : StrictMono x) (hz : StrictMono z)
    (he : area x = area z) (hg : ∀ k ≤ area x, g k x = g k z)
    (m : ℕ) (hm : mass (base n) ≤ m) : obs x m = obs z m := by
  have h := area_eq x hx
  have h' := area_eq z hz
  by_cases hi : mass x < m
  · rw [above x hx m hi,above z hz m (by omega)]
  let k := mass x - m
  have ht := scaled x hx m k (by unfold k; omega)
  have hu := scaled z hz m k (by unfold k; omega)
  have hn := skew z hz _ _ h'
  rw [ground] at hn
  have ng : g (area z) z ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hn
    exact (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (nz z hz)) hn
  rw [hg k (by unfold k; omega),hg (area x) le_rfl,he] at ht
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k : (k.factorial:ℤ) ≠ 0)
    (mul_right_cancel₀ ng (ht.trans hu.symm))

def holes (x : Vec n) (j : Fin n) := range (x j) \ (Iio j).image x
def hooks (x : Vec n) : ℤ := ∏ j, ∏ a ∈ holes x j, ((x j:ℤ)-a)
lemma hook_product (x : Vec n) (hx : StrictMono x) :
    V (v x)*hooks x = fac x := by
  unfold V hooks fac
  rw [det_vandermonde, prod_comm' (t':=univ) (s':=fun j => Iio j)
    (by intro i j; simp), ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have sub : (Iio j).image x ⊆ range (x j) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hx (mem_Iio.mp hi))
  have hr := prod_sdiff (f:=fun a : ℕ => (x j:ℤ)-a) sub
  rw [prod_image hx.injective.injOn] at hr
  simp only [v,holes]
  rw [mul_comm,hr,← prod_range_add_one_eq_factorial, ← prod_range_reflect (fun i => i+1) (x j),
    Nat.cast_prod]
  apply prod_congr rfl
  intro a ha
  have := mem_range.mp ha
  omega

def Packed (p : ℕ) (x : Vec n) : Prop :=
  ∀ j a, a < x j → (x j : ZMod p) = a → ∃ i, x i = a

lemma top (p : ℕ) [Fact p.Prime] (x : Vec n) (hx : StrictMono x) (hp : Packed p x) :
    (obs x (mass x) : ZMod p) ≠ 0 := by
  have e := edge x hx
  rw [split_num,← hook_product x hx] at e
  rw [mul_left_cancel₀ (nz x hx) e,hooks,Int.cast_prod]
  apply prod_ne_zero_iff.mpr
  intro j _
  rw [Int.cast_prod]
  apply prod_ne_zero_iff.mpr
  intro a ha
  simp only [holes,mem_sdiff,mem_range] at ha
  push_cast
  apply sub_ne_zero.mpr
  intro eq
  obtain ⟨i,hi⟩ := hp j a ha.1 eq
  exact ha.2 (mem_image.mpr ⟨i,mem_Iio.mpr (hx.lt_iff_lt.mp (hi ▸ ha.1)),hi⟩)
end Top

section Recover
variable {n p : ℕ}
lemma perm_score (x y : Vec n) (hx : StrictMono x) (σ : Equiv.Perm (Fin n)) :
    score (x ∘ σ) y = score x y := by
  have h := score_spec (x ∘ σ) y
  have e1 : alt (v (x ∘ σ)) y = (Equiv.Perm.sign σ:ℤ)*alt (v x) y := by
    convert det_permute σ (Matrix.of (fun i j => fall (v x i) (y j))) using 1; all_goals rfl
  have e2 : V (v (x ∘ σ)) = (Equiv.Perm.sign σ:ℤ)*V (v x) := by
    convert det_permute σ (vandermonde (v x)) using 1; all_goals rfl
  rw [e1,e2,score_spec x y,← mul_assoc] at h
  exact (mul_left_cancel₀ (mul_ne_zero (Units.ne_zero _) (nz x hx)) h).symm

def Match (p : ℕ) (x c : Vec n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, (x (σ i):ZMod p) = (c i:ZMod p)

theorem transfer (x c : Vec n) (hx : StrictMono x) (h : Match p x c) (m : ℕ) :
    (obs x m:ZMod p) = obs c m := by
  obtain ⟨σ,hσ⟩ := h
  simp only [obs,Int.cast_sum]
  apply sum_congr rfl
  intro y _
  rw [← perm_score x y hx σ]
  exact score_mod _ _ _ hσ

def IsCore (p : ℕ) (x c : Vec n) := StrictMono c ∧ Packed p c ∧ Match p x c

theorem exists_core (p : ℕ) (x : Vec n) (hx : StrictMono x) : ∃ c, IsCore p x c := by
  classical
  let P := fun m => ∃ y : Vec n, StrictMono y ∧ Match p x y ∧ mass y = m
  have start : P (mass x) := ⟨x,hx,⟨Equiv.refl _,fun _ => rfl⟩,rfl⟩
  have ex : ∃ m, P m := ⟨_,start⟩
  obtain ⟨y,hy,⟨σ,he⟩,hmin⟩ := Nat.find_spec ex
  refine ⟨y,hy,?_,σ,he⟩
  intro j a lt eq
  by_contra! none
  let z := Function.update y j a
  have inj : Function.Injective z := by
    intro i k e
    simp only [z,Function.update_apply] at e
    split_ifs at e <;> first | exact hy.injective e | grind
  let τ := Tuple.sort z
  have mono : StrictMono (z ∘ τ) := (Tuple.monotone_sort z).strictMono_of_injective
    (inj.comp τ.injective)
  have le : mass y ≤ mass (z ∘ τ) := by
    rw [hmin]
    refine Nat.find_min' ex ⟨_,mono,⟨τ.trans σ,?_⟩,rfl⟩
    intro i
    change (x (σ (τ i)):ZMod p) = (z (τ i):ZMod p)
    rw [he]
    simp only [z,Function.update_apply]
    split <;> grind
  unfold mass at le
  simp only [Function.comp_apply,Equiv.sum_comp τ z] at le
  have hlt : ∑ i,z i < ∑ i,y i := by
    apply sum_lt_sum _ ⟨j,mem_univ j,by simpa [z] using lt⟩
    intro i _
    simp only [z,Function.update_apply]
    split <;> grind
  exact hlt.not_ge le

/-- The top nonzero normalized observation in characteristic p is at the packed mass. -/
theorem recover [Fact p.Prime] (x c : Vec n) (hx : StrictMono x) (hc : IsCore p x c) :
    (obs x (mass c) : ZMod p) ≠ 0 ∧
    ∀ m > mass c, (obs x m : ZMod p) = 0 := by
  constructor
  · rw [transfer _ _ hx hc.2.2]
    exact top p c hc.1 hc.2.1
  intro m lt
  rw [transfer _ _ hx hc.2.2,above c hc.1 m lt,Int.cast_zero]

theorem same_mass [Fact p.Prime] {x z c d : Vec n} (hx : StrictMono x) (hz : StrictMono z)
    (he : area x = area z) (hg : ∀ k ≤ area x, g k x = g k z)
    (hc : IsCore p x c) (hd : IsCore p z d) : mass c = mass d := by
  have a := recover x c hx hc
  have b := recover z d hz hd
  rcases lt_trichotomy (mass c) (mass d) with lt|eq|gt
  · apply (b.1 ?_).elim
    rw [← equal_obs x z hx hz he hg _ (by have := area_eq d hd.1; omega)]
    exact a.2 _ lt
  · exact eq
  · apply (a.1 ?_).elim
    rw [equal_obs x z hx hz he hg _ (by have := area_eq c hc.1; omega)]
    exact b.2 _ gt
end Recover

section Two
variable {n : ℕ}

lemma gap_le {x : Vec (n+1)} (hx : StrictMono x) (h : Packed 2 x) (i : Fin n) :
    x i.succ ≤ x i.castSucc + 2 := by
  by_contra! hn
  have ht : x i.succ - 2 < x i.succ := by omega
  have eq : (x i.succ : ZMod 2) = ↑(x i.succ-2:ℕ) := by
    rw [Nat.cast_sub (by omega)]
    simp [show (2:ZMod 2) = 0 by decide]
  obtain ⟨j,hj⟩ := h i.succ _ ht eq
  have ha : j < i.succ := hx.lt_iff_lt.mp (by omega)
  have hb : i.castSucc < j := hx.lt_iff_lt.mp (by omega)
  simp only [Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *
  omega

lemma gap_ge {x : Vec (n+1)} (hx : StrictMono x) (h : Packed 2 x) (i : Fin n)
    (hi : i.val < x i.castSucc) : x i.castSucc + 2 ≤ x i.succ := by
  by_contra! hn
  have hs := hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have he : x i.succ = x i.castSucc + 1 := by omega
  have sub : range (x i.castSucc) ⊆ (Iio i.castSucc).image x := by
    intro a ha
    have lt := mem_range.mp ha
    have eq : (x i.castSucc : ZMod 2) = ↑a ∨ (x i.succ : ZMod 2) = ↑a := by
      rw [he,Nat.cast_add,Nat.cast_one]
      exact (by decide +kernel : ∀ u v : ZMod 2, u = v ∨ u+1=v) _ _
    have ex : ∃ j, x j = a := eq.elim (h _ _ lt) (h _ _ (by omega : a < x i.succ))
    obtain ⟨j,hj⟩ := ex
    exact mem_image.mpr ⟨j,mem_Iio.mpr (hx.lt_iff_lt.mp (by omega)),hj⟩
  have le := le_trans (card_le_card sub) card_image_le
  simp at le
  omega

lemma persist {x y : Vec (n+1)} (hx : StrictMono x) (hy : StrictMono y)
    (px : Packed 2 x) (py : Packed 2 y) (i j : Fin (n+1)) (lt : y i < x i) (le : i ≤ j) :
    y j < x j := by
  induction j using Fin.induction with
  | zero =>
    have e : i = 0 := le_antisymm le (Fin.zero_le i)
    exact e ▸ lt
  | succ j ih =>
    by_cases eq : i = j.succ
    · exact eq ▸ lt
    have prev := ih (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne le eq))
    have hh := base_le y hy j.castSucc
    change j.val ≤ y j.castSucc at hh
    have ha := gap_ge hx px j (by omega)
    have hb := gap_le hy py j
    omega

lemma unique_two {x y : Vec n} (hx : StrictMono x) (hy : StrictMono y)
    (px : Packed 2 x) (py : Packed 2 y) (he : mass x = mass y) : x = y := by
  cases n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n =>
    have le : ∀ i, x i ≤ y i := by
      intro i
      by_contra! lt
      have ls : ∀ j, y j ≤ x j := by
        intro j
        by_contra! gt
        rcases le_total i j with h|h
        · exact (persist hx hy px py i j lt h).not_ge gt.le
        · exact (persist hy hx py px j i gt h).not_ge lt.le
      exact (ne_of_lt lt) ((sum_eq_sum_iff_of_le (s:=univ) (fun j _ => ls j)).mp he.symm i (mem_univ i))
    exact funext (fun i => (sum_eq_sum_iff_of_le (s:=univ) (fun j _ => le j)).mp he i (mem_univ i))

theorem two_core {x z c d : Vec n} (hx : StrictMono x) (hz : StrictMono z)
    (he : area x = area z) (hg : ∀ k ≤ area x, g k x = g k z)
    (hc : IsCore 2 x c) (hd : IsCore 2 z d) : c = d :=
  unique_two hc.1 hd.1 hc.2.1 hd.2.1 (same_mass hx hz he hg hc hd)
end Two

section Shapes
variable {n : ℕ}

def row (n : ℕ) (i : Fin n) := n-1-i.val
def beads (n : ℕ) (D : YoungDiagram) : Vec n := fun i => D.rowLen (row n i) + i.val
lemma strict (n : ℕ) (D : YoungDiagram) : StrictMono (beads n D) := by
  intro i j lt
  have h := D.rowLen_anti (row n j) (row n i) (by unfold row; omega)
  unfold beads
  omega

def boxes (x : Vec n) := univ.biUnion (fun i => ({row n i} : Finset ℕ) ×ˢ range (x i - i.val))
lemma box_mem (x : Vec n) (a b : ℕ) :
    (a,b) ∈ boxes x ↔ ∃ i, a = row n i ∧ b < x i-i.val := by simp [boxes]; grind

lemma boxes_eq (n : ℕ) (D : YoungDiagram) (bound : D.colLen 0 ≤ n) :
    boxes (beads n D) = D.cells := by
  ext ⟨a,b⟩
  rw [box_mem,mem_cells,mem_iff_lt_rowLen]
  constructor
  · rintro ⟨i,rfl,h⟩
    simpa [beads] using h
  · intro h
    have lt : a < D.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
    let i : Fin n := ⟨n-1-a,by omega⟩
    have e : a = row n i := by unfold row i; simp; omega
    exact ⟨i,e,by simpa [beads,← e] using h⟩

lemma box_card (x : Vec n) (hx : StrictMono x) : (boxes x).card = area x := by
  unfold boxes
  rw [card_biUnion]
  · have he : ∀ i, x i - i.val + i.val = x i := by
      intro i
      exact Nat.sub_add_cancel (base_le x hx i)
    have hs := sum_congr (s₁:=univ) rfl (fun i _ => he i)
    rw [sum_add_distrib] at hs
    simp only [card_product,card_singleton,one_mul,card_range]
    unfold area mass base
    exact (Nat.sub_eq_of_eq_add hs.symm).symm
  · intro i _ j _ ne
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    simp [row] at ha hb
    omega

lemma area_beads (D : YoungDiagram) (h : D.colLen 0 ≤ n) :
    area (beads n D) = D.cells.card := by rw [← box_card _ (strict n D),boxes_eq n D h]

lemma widths (x : Vec n) (hx : StrictMono x) {i j : Fin n} (le : i ≤ j) :
    x i-i.val ≤ x j-j.val := by
  suffices ∀ a : ℕ, ∀ k : Fin n, k.val = i.val+a → x i-i.val ≤ x k-k.val from
    this (j.val-i.val) j (by omega)
  intro a
  induction a with
  | zero =>
    intro k e
    have : k=i := Fin.ext (by omega)
    subst k; exact le_rfl
  | succ a ih =>
    intro k e
    let u : Fin n := ⟨i.val+a,by omega⟩
    have b := ih u rfl
    have eq : u.val = i.val+a := rfl
    have h := hx (show u < k by omega)
    omega

def shape (x : Vec n) (hx : StrictMono x) : YoungDiagram where
  cells := boxes x
  isLowerSet := by
    rintro ⟨a,b⟩ ⟨c,d⟩ le mem
    have h1 : c ≤ a := le.1
    have h2 : d ≤ b := le.2
    obtain ⟨i,rfl,lt⟩ := (box_mem x a b).mp mem
    unfold row at h1
    let j : Fin n := ⟨n-1-c,by omega⟩
    apply (box_mem x c d).mpr
    exact ⟨j,by unfold row j; simp; omega,lt_of_lt_of_le (by omega : d < x i - i.val)
      (widths x hx (show i ≤ j by change i.val ≤ n-1-c; omega))⟩

lemma shape_bound (x : Vec n) (hx : StrictMono x) : (shape x hx).colLen 0 ≤ n := by
  by_contra! h
  obtain ⟨i,e,_⟩ := (box_mem x n 0).mp (mem_iff_lt_colLen.mpr h)
  unfold row at e
  omega

lemma beads_shape (x : Vec n) (hx : StrictMono x) : beads n (shape x hx) = x := by
  funext i
  have e : (shape x hx).rowLen (row n i) = x i-i.val := by
    apply eq_of_forall_lt_iff
    intro j
    rw [← mem_iff_lt_rowLen]
    change (row n i,j) ∈ boxes x ↔ _
    rw [box_mem]
    constructor
    · rintro ⟨k,hk,h⟩
      have : k = i := by unfold row at hk; omega
      exact this ▸ h
    · exact fun h => ⟨i,rfl,h⟩
  unfold beads
  rw [e]; exact Nat.sub_add_cancel (base_le x hx i)
end Shapes

section Chains
/- The Walk decomposition and finite enumeration of predecessors below are
adapted from @Deldor14 and @masmt555, merged Left to Solve reduction #249602.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-444983.R1.H3.R1.lean -/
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

private def down (D : YoungDiagram) : Finset YoungDiagram :=
  (D.cells.image (fun z => pack (D.cells.erase z))).filter
    (fun E => E ≤ D ∧ D.cells.card = E.cells.card+1)

private lemma mem_down {D E : YoungDiagram} : E ∈ down D ↔ E ≤ D ∧ D.cells.card = E.cells.card+1 := by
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


def census (D : YoungDiagram) (k : ℕ) :=
  {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
    c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard

private lemma census_eq (D : YoungDiagram) (k : ℕ) : census D k = walks down k D := by
  rw [←count]
  unfold census Walk
  rw [← Nat.card_coe_set_eq]
  simp only [mem_down]
  rfl

variable {n : ℕ}

lemma bead_mono {D E : YoungDiagram} (h : E ≤ D) (i : Fin n) :
    beads n E i ≤ beads n D i := by
  apply Nat.add_le_add_right
  by_contra! lt
  have hm := mem_iff_lt_rowLen.mpr lt
  exact Nat.lt_irrefl _ (mem_iff_lt_rowLen.mp (show (_,_) ∈ D from h hm))

lemma bead_inj {D E : YoungDiagram} (hd : D.colLen 0 ≤ n) (he : E.colLen 0 ≤ n)
    (h : beads n D = beads n E) : D = E := by
  apply YoungDiagram.ext
  rw [← boxes_eq n D hd,← boxes_eq n E he,h]

lemma one_dec (x y : Vec n) (le : ∀ j, y j ≤ x j)
    (eq : mass x = mass y + 1) : ∃ i, 0 < x i ∧ dec x i = y := by
  have lt : mass y < mass x := by omega
  obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt lt
  have hh : ∀ j, y j ≤ dec x i j := by
    intro j
    by_cases h : j = i
    · subst j; simp [dec]; omega
    simpa [dec,h] using le j
  have ht := down_mass x i (by omega)
  have hm : mass y = mass (dec x i) := by omega
  exact ⟨i,by omega,funext fun j =>
    ((sum_eq_sum_iff_of_le (s:=univ) (fun a _ => hh a)).mp hm j (mem_univ j)).symm⟩

lemma down_shape {D : YoungDiagram} (hd : D.colLen 0 ≤ n) (i : Fin n)
    (hl : legal (beads n D) i) :
    shape (dec (beads n D) i) (less _ (strict n D) _ hl) ∈ down D := by
  rw [mem_down]
  let x := beads n D
  have hx := strict n D
  constructor
  · change boxes (dec x i) ⊆ D.cells
    rw [← boxes_eq n D hd]
    rintro ⟨a,b⟩ h
    obtain ⟨j,e,hj⟩ := (box_mem (dec x i) a b).mp h
    apply (box_mem _ _ _).mpr
    refine ⟨j,e,?_⟩
    change b < x j-j.val
    simp only [dec,Function.update_apply] at hj
    split at hj <;> subst_vars <;> omega
  · change D.cells.card = (boxes (dec x i)).card + 1
    rw [← area_beads D hd,box_card _ (less _ hx _ hl)]
    have e := down_mass x i hl.1
    have a := area_eq _ hx
    have b := area_eq _ (less _ hx _ hl)
    unfold x at *
    omega

lemma walk_g (D : YoungDiagram) (hd : D.colLen 0 ≤ n) (k : ℕ) :
    g k (beads n D) = ↑(walks down k D) := by
  classical
  induction k generalizing D with
  | zero => simp [walks,g]
  | succ k ih =>
    rw [g, walks,Nat.cast_sum, ← sum_filter]
    let f := fun (i : Fin n) (hi : i ∈ univ.filter (legal (beads n D))) =>
      shape (dec (beads n D) i) (less _ (strict n D) i (mem_filter.mp hi).2)
    apply sum_bij f
    · exact fun i hi => down_shape hd i (mem_filter.mp hi).2
    · intro i hi j hj he
      have e := congrArg (beads n) he
      simp only [f,beads_shape] at e
      by_contra ne
      have a := congrFun e i
      simp only [dec,Function.update_self,Function.update_of_ne ne] at a
      have hpos := (mem_filter.mp hi).2.1
      omega
    · intro E he
      obtain ⟨sub,sz⟩ := mem_down.mp he
      have hE : E.colLen 0 ≤ n := by
        by_contra! lt
        have hm : (n,0) ∈ E := mem_iff_lt_colLen.mpr lt
        exact hd.not_gt (mem_iff_lt_colLen.mp (sub hm))
      have hs : mass (beads n D) = mass (beads n E) + 1 := by
        rw [area_eq _ (strict n D),area_eq _ (strict n E),area_beads D hd,area_beads E hE,sz]
        omega
      obtain ⟨i,pos,e⟩ := one_dec _ _ (bead_mono sub) hs
      have hi : legal (beads n D) i := ⟨pos, by rw [e]; exact (strict n E).injective⟩
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,bead_inj (shape_bound _ _) hE ?_⟩
      simp only [f,beads_shape,e]
    · intro i hi
      rw [← ih (f i hi) (shape_bound _ _)]
      simp only [f,beads_shape]

theorem census_g (D : YoungDiagram) (hd : D.colLen 0 ≤ n) (k : ℕ) :
    g k (beads n D) = ↑(census D k) := by rw [census_eq,walk_g D hd]
end Chains

section Main
variable {h p : ℕ}

/-- Normalization computed solely from the deletion census. -/
def B (D : YoungDiagram) (k : ℕ) : ℤ :=
  ((D.cells.card.factorial : ℤ) * census D (D.cells.card - k)) /
    (((D.cells.card-k).factorial : ℤ) * census D D.cells.card)

lemma normalized (D : YoungDiagram) (hd : D.colLen 0 ≤ h) (k : ℕ) (hk : k ≤ D.cells.card) :
    B D k = obs (beads h D) (mass (base h)+k) := by
  let x := beads h D
  have hx := strict h D
  have ha := area_beads D hd
  have hm := area_eq _ hx
  have hn := skew _ hx _ _ hm
  rw [ground] at hn
  have ng : g (area x) x ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hn
    exact (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (nz _ hx)) hn
  have hu := scaled _ hx (mass (base h)+k) (D.cells.card-k) (by omega)
  rw [ha] at hu
  unfold x at ng
  rw [ha] at ng
  unfold B
  rw [← census_g D hd,← census_g D hd,← hu]
  let d : ℤ := ((D.cells.card-k).factorial:ℤ)*g D.cells.card (beads h D)
  have h0 : d ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) ng
  rw [show ((D.cells.card-k).factorial:ℤ)*obs (beads h D) (mass (base h)+k)*g D.cells.card (beads h D) =
    obs (beads h D) (mass (base h)+k)*d by unfold d; ring]
  exact Int.mul_ediv_cancel _ h0

/-- A core uses the same number of padded beads. Packed means that every smaller
nonnegative position on the same runner is already occupied. Match preserves
the runner counts bijectively. -/
def DiagramCore (p h : ℕ) (D C : YoungDiagram) :=
  C.colLen 0 ≤ h ∧ IsCore p (beads h D) (beads h C)

theorem diagram_core_exists (p : ℕ) (D : YoungDiagram) (_hd : D.colLen 0 ≤ h) :
    ∃ C, DiagramCore p h D C := by
  obtain ⟨c,hc⟩ := exists_core p _ (strict h D)
  exact ⟨shape c hc.1,shape_bound _ _,by rw [beads_shape]; exact hc⟩

theorem core_le [Fact p.Prime] {D C : YoungDiagram} (hd : D.colLen 0 ≤ h)
    (hc : DiagramCore p h D C) : C.cells.card ≤ D.cells.card := by
  have hh := (recover _ _ (strict h D) hc.2).1
  by_contra! lt
  have he := area_eq _ (strict h D)
  have hf := area_eq _ (strict h C)
  rw [area_beads D hd] at he
  rw [area_beads C hc.1] at hf
  rw [above _ (strict h D) _ (by omega),Int.cast_zero] at hh
  exact hh rfl

/-- The p-core area is exactly the last nonvanishing normalized observation mod p. -/
theorem last_nonzero [Fact p.Prime] {D C : YoungDiagram} (hd : D.colLen 0 ≤ h)
    (hc : DiagramCore p h D C) :
    IsGreatest {k : ℕ | k ≤ D.cells.card ∧ (B D k : ZMod p) ≠ 0} C.cells.card := by
  have e := area_eq _ (strict h C)
  rw [area_beads C hc.1] at e
  have hh := recover _ _ (strict h D) hc.2
  refine ⟨⟨core_le hd hc,?_⟩,?_⟩
  · rw [normalized D hd _ (core_le hd hc),← e]
    exact hh.1
  · intro k hk
    change k ≤ D.cells.card ∧ (B D k : ZMod p) ≠ 0 at hk
    by_contra! lt
    apply hk.2
    rw [normalized D hd k hk.1]
    exact hh.2 _ (by omega)

theorem prime_core_area [Fact p.Prime] {D E C K : YoungDiagram}
    (hd : D.colLen 0 ≤ h) (he : E.colLen 0 ≤ h) (size : D.cells.card = E.cells.card)
    (same : ∀ k ≤ D.cells.card, census D k = census E k)
    (hc : DiagramCore p h D C) (hk : DiagramCore p h E K) : C.cells.card = K.cells.card := by
  have a := area_eq _ (strict h C)
  have b := area_eq _ (strict h K)
  rw [area_beads C hc.1] at a
  rw [area_beads K hk.1] at b
  have eq := same_mass (strict h D) (strict h E)
    (by rw [area_beads D hd,area_beads E he,size])
    (by rw [area_beads D hd]; intro k l; rw [census_g D hd,census_g E he,same k l]) hc.2 hk.2
  omega

/-- No size bound, no hypothesis on the number of corners or on either core. -/
theorem two_core_equal {D E C K : YoungDiagram}
    (hd : D.colLen 0 ≤ h) (he : E.colLen 0 ≤ h) (size : D.cells.card = E.cells.card)
    (same : ∀ k ≤ D.cells.card, census D k = census E k)
    (hc : DiagramCore 2 h D C) (hk : DiagramCore 2 h E K) : C = K := by
  apply bead_inj hc.1 hk.1
  apply two_core (strict h D) (strict h E) _ _ hc.2 hk.2
  · rw [area_beads D hd,area_beads E he,size]
  · rw [area_beads D hd]
    intro k l
    rw [census_g D hd,census_g E he,same k l]

theorem common_two_core {D E : YoungDiagram}
    (hd : D.colLen 0 ≤ h) (he : E.colLen 0 ≤ h) (size : D.cells.card = E.cells.card)
    (same : ∀ k ≤ D.cells.card, census D k = census E k) :
    ∃ C, DiagramCore 2 h D C ∧ DiagramCore 2 h E C := by
  obtain ⟨C,hc⟩ := diagram_core_exists 2 D hd
  obtain ⟨K,hk⟩ := diagram_core_exists 2 E he
  exact ⟨C,hc,(two_core_equal hd he size same hc hk).symm ▸ hk⟩
end Main

end Core
end
