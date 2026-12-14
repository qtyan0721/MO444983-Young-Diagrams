import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace SevenBound
set_option maxHeartbeats 2000000

lemma consecutive (x : ℤ) : 2 ∣ x^2-x := by
  induction x using Int.induction_on with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    exact ⟨k+n, by rw [mul_add, ← h]; ring⟩
  | pred n ih =>
    obtain ⟨k,h⟩ := ih
    exact ⟨k+n+1, by rw [mul_add, mul_add, ← h]; ring⟩

lemma fourFactors (x : ℤ) : 8 ∣ x^4-2*x^3-x^2+2*x := by
  obtain ⟨k,h⟩ := consecutive x
  obtain ⟨j,hj⟩ := consecutive k
  refine ⟨j, ?_⟩
  calc
    _ = (x^2-x)*(x^2-x-2) := by ring
    _ = 4*(k^2-k) := by rw [h]; ring
    _ = _ := by rw [hj]; ring

def mom (i : ℕ) (s : List ℤ) : ℤ := (s.map (fun x => x^i)).sum

lemma total (s : List ℤ) : 8 ∣ mom 4 s - 2*mom 3 s - mom 2 s + 2*mom 1 s := by
  induction s with
  | nil => simp [mom]
  | cons x s ih =>
    have h := fourFactors x
    simp only [mom, List.map_cons, List.sum_cons, pow_one] at *
    omega

theorem cubic (s t : List ℤ) (h1 : mom 1 s = mom 1 t)
    (h2 : mom 2 s = mom 2 t) (h4 : mom 4 s = mom 4 t) :
    4 ∣ mom 3 t - mom 3 s := by
  have hs := total s
  have ht := total t
  omega

lemma sixFactors (x : ℤ) : 45 ∣ x^6-5*x^4+4*x^2 := by
  have tab : ∀ i : Fin 45, 45 ∣ (i.val:ℤ)^6-5*(i.val:ℤ)^4+4*(i.val:ℤ)^2 := by
    decide
  let i : Fin 45 := ⟨(x%45).toNat,by omega⟩
  have e : (i.val:ℤ) = x%45 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have h := tab i
  rw [e] at h
  have u := Int.mod_modEq x 45
  have v := ((u.pow 6).sub ((u.pow 4).mul_left 5)).add ((u.pow 2).mul_left 4)
  exact Int.modEq_zero_iff_dvd.mp (v.symm.trans h.modEq_zero_int)

lemma sixth (s : List ℤ) : 45 ∣ mom 6 s - 5*mom 4 s + 4*mom 2 s := by
  induction s with
  | nil => simp [mom]
  | cons x s ih =>
    obtain ⟨a,ha⟩ := sixFactors x
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+b, ?_⟩
    simp only [mom, List.map_cons, List.sum_cons] at hb ⊢
    rw [mul_add (45:ℤ) a b, ← ha, ← hb]
    ring

theorem oddPart (s t : List ℤ) (h2 : mom 2 s = mom 2 t)
    (h4 : mom 4 s = mom 4 t) (z : ℤ) (h6 : mom 6 t - mom 6 s = 2*z) :
    45 ∣ z := by
  obtain ⟨a,ha⟩ := sixth s
  obtain ⟨b,hb⟩ := sixth t
  rw [h2,h4] at ha
  refine ⟨23*(b-a)-z, ?_⟩
  linear_combination 23*hb - 23*ha - 23*h6

theorem sieve (s t : List ℤ) (h1 : mom 1 s = mom 1 t)
    (h2 : mom 2 s = mom 2 t) (h4 : mom 4 s = mom 4 t)
    (z : ℤ) (hz : z = 2*mom 1 s * (4*(mom 3 t - mom 3 s)))
    (h6 : mom 6 t - mom 6 s = 2*z)
    (h11 : 11 ∣ z)
    (h13 : 13 ∣ z)
    (h17 : 17 ∣ z)
    (h19 : 19 ∣ z)
    (h23 : 23 ∣ z)
    (h29 : 29 ∣ z)
    (h31 : 31 ∣ z)
    (h37 : 37 ∣ z)
    (h41 : 41 ∣ z)
    (h43 : 43 ∣ z)
    (h53 : 53 ∣ z)
    (h47 : 47 ∣ z ∨ 47 ∣ z-15)
    (small : z.natAbs < 109356933005525256480) : z = 0 := by
  have h0 := oddPart s t h2 h4 z h6
  clear h6
  obtain ⟨k,hk⟩ := cubic s t h1 h2 h4
  have h32 : 32 ∣ z := ⟨mom 1 s * k, by rw [hz,hk]; ring⟩
  have g0 : 1440 ∣ z := (show IsCoprime (45:ℤ) 32 from ⟨5,-7,by norm_num⟩).mul_dvd h0 h32
  have c11 : IsCoprime (1440:ℤ) 11 := ⟨10,-1309,by norm_num⟩
  have g11 : 15840 ∣ z := c11.mul_dvd g0 h11
  have c13 : IsCoprime (15840:ℤ) 13 := ⟨11,-13403,by norm_num⟩
  have g13 : 205920 ∣ z := c13.mul_dvd g11 h13
  have c17 : IsCoprime (205920:ℤ) 17 := ⟨16,-193807,by norm_num⟩
  have g17 : 3500640 ∣ z := c17.mul_dvd g13 h17
  have c19 : IsCoprime (3500640:ℤ) 19 := ⟨5,-921221,by norm_num⟩
  have g19 : 66512160 ∣ z := c19.mul_dvd g17 h19
  have c23 : IsCoprime (66512160:ℤ) 23 := ⟨1,-2891833,by norm_num⟩
  have g23 : 1529779680 ∣ z := c23.mul_dvd g19 h23
  have c29 : IsCoprime (1529779680:ℤ) 29 := ⟨9,-474759211,by norm_num⟩
  have g29 : 44363610720 ∣ z := c29.mul_dvd g23 h29
  have c31 : IsCoprime (44363610720:ℤ) 31 := ⟨22,-31483852769,by norm_num⟩
  have g31 : 1375271932320 ∣ z := c31.mul_dvd g29 h31
  have c37 : IsCoprime (1375271932320:ℤ) 37 := ⟨34,-1263763397267,by norm_num⟩
  have g37 : 50885061495840 ∣ z := c37.mul_dvd g31 h37
  have c41 : IsCoprime (50885061495840:ℤ) 41 := ⟨7,-8687693426119,by norm_num⟩
  have g41 : 2086287521329440 ∣ z := c41.mul_dvd g37 h41
  have c43 : IsCoprime (2086287521329440:ℤ) 43 := ⟨7,-339628201146653,by norm_num⟩
  have g43 : 89710363417165920 ∣ z := c43.mul_dvd g41 h43
  have c53 : IsCoprime (89710363417165920:ℤ) 53 := ⟨38,-64320637921741603,by norm_num⟩
  have g53 : 4754649261109793760 ∣ z := c53.mul_dvd g43 h53
  obtain ⟨r,hr⟩ := g53
  clear g0 g11 g13 g17 g19 g23 g29 g31 g37 g41 g43 h0 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h53 h32 hk h1 h2 h4 hz
  have lo : -23 < r ∧ r < 23 := by
    clear h47
    omega
  clear small
  have zero : r = 0 := by
    rcases h47 with ⟨i,hi⟩|⟨i,hi⟩
    · have key : r = 47*(11*i-1112790252600164497*r) := by
        linear_combination 11*hi - 11*hr
      generalize 11*i-1112790252600164497*r = t at key
      clear hi hr
      omega
    · have key : r - 165 = 47*(11*i-1112790252600164497*r) := by
        linear_combination 11*hi - 11*hr
      generalize 11*i-1112790252600164497*r = t at key
      clear hi hr
      omega
  rw [hr,zero,mul_zero]

#print axioms cubic
#print axioms oddPart
#print axioms sieve
end SevenBound
