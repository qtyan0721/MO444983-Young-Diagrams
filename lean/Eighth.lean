import HookFilter

/-! MO 444983. Two independent arithmetic tests on the eighth hook
moment. The terminal identities and the core-to-residue implication are
inputs, not asserted here as consequences of the census. -/
noncomputable section
namespace Core
open Finset
variable {h : ℕ}

def C8 (n m : ℤ) := 78*m - 39*n^2 - 8365*n - 365768

def odd8 (a : ℤ) : ℤ := if a%2=0 then 0 else
  a^8-56*a^6+784*a^4-2304*a^2

def residue7 (a : ℤ) : ℤ := (a%7)^8-4*(a%7)^2

lemma seven_flat (a : ℤ) : (49:ℤ) ∣ (a^8-4*a^2) - residue7 a := by
  have t : ∀ u : ZMod 49, u^8-4*u^2 =
      ((u.val%7:ℕ) : ZMod 49)^8-4*((u.val%7:ℕ) : ZMod 49)^2 := by decide +kernel
  have e : (((a:ZMod 49).val%7:ℕ) : ℤ) = a%7 := by
    have := ZMod.val_intCast (n:=49) a
    omega
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mp
  unfold residue7
  rw [← e]
  push_cast
  exact sub_eq_zero.mpr (t a)

lemma even_eighth (a : ℤ) :
    (16384:ℤ) ∣ (a^8-56*a^6+784*a^4-2304*a^2) - odd8 a := by
  unfold odd8
  split
  · obtain ⟨b,hb⟩ : (2:ℤ) ∣ a := by omega
    have e : (64:ℤ) ∣ b^8-14*b^6+49*b^4-36*b^2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 64).mp
      push_cast
      exact (by decide +kernel : ∀ u : ZMod 64, u^8-14*u^6+49*u^4-36*u^2=0) b
    obtain ⟨k,hk⟩ := e
    refine ⟨k,?_⟩
    rw [hb]
    linear_combination 256*hk
  · simp

lemma flat_sum (x : Vec h) (u v w m : ℤ) (f : ℤ → ℤ)
    (pt : ∀ a : ℤ, m ∣ (a^8-u*a^6+v*a^4-w*a^2) - f a) :
    m ∣ (moment x 8 - u*moment x 6 + v*moment x 4 - w*moment x 2) - weighted x f := by
  unfold moment weighted
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact dvd_sum fun _ _ => dvd_sum fun _ _ => pt _

/-- The coefficient of the mixed discrepancy, derived from the
degree 9 and 10 log equations and the hook generating function. -/
theorem mixed8 {n m x z d e f : ℤ}
    (h9 : 3*e = 72*d*x + 96*n*x*z - 7720*x*z)
    (h10 : x*(6*m*z+90*d-3*n^2*z-265*n*z-15666*z)=0)
    (hooks : f = e + 28*(32*n*x*z - 12*x*d - 20*(4*n+82)*x*z) - 560*x*z) :
    15*(f-56*(-104*(x*z))) = 4*(C8 n m)*(x*z) := by
  unfold C8
  linear_combination 15*hooks + 5*h9 - 52*h10

theorem two_tests {a b : Vec h} {n m t : ℤ}
    (e2 : moment a 2 = moment b 2) (e4 : moment a 4 = moment b 4)
    (gap6 : moment b 6 - moment a 6 = -104*t)
    (gap8 : 15*(moment b 8 - moment a 8-56*(-104*t))=4*C8 n m*t)
    (seven : (7:ℤ) ∣ t)
    (res : weighted a residue7 = weighted b residue7) :
    (49:ℤ) ∣ C8 n m*t ∧
    (weighted a odd8 = weighted b odd8 → (4096:ℤ) ∣ C8 n m*t) := by
  have aux (y : Vec h) := flat_sum y 0 0 4 49 residue7 (by simpa using seven_flat)
  have hs := dvd_sub (aux b) (aux a)
  rw [res,e2] at hs
  obtain ⟨k,hk⟩ := hs
  obtain ⟨u,hu⟩ := seven
  constructor
  · have d : (49:ℤ) ∣ 4*(C8 n m*t) := by
      refine ⟨15*k+12480*u,?_⟩
      linear_combination 15*hk - gap8 + 87360*hu
    exact Int.dvd_of_dvd_mul_right_of_gcd_one d (by decide)
  intro ho
  have hr := dvd_sub (flat_sum b 56 784 2304 16384 odd8 even_eighth)
    (flat_sum a 56 784 2304 16384 odd8 even_eighth)
  rw [ho,e2,e4] at hr
  obtain ⟨l,hl⟩ := hr
  have aux2 : 4*(C8 n m*t) = 4*(4096*(15*l)) := by
    linear_combination 15*hl - gap8 + 840*gap6
  exact ⟨15*l,mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) aux2⟩

/-- The parity test only uses the second moment modulo 2. -/
theorem core_parity {n m w k : ℤ} (area : n=k+2*w)
    (parity : m%2 = w%2) (core : k%4=2 ∨ k%4=3) :
    C8 n m % 4 = 2 := by
  have t : ∀ a b : ZMod 4, b.val = 2 ∨ b.val = 3 →
      78*a - 39*(b+2*a)^2 - 8365*(b+2*a) - 365768 = 2 := by decide +kernel
  have eq : ((k:ZMod 4).val:ℤ) = k%4 := ZMod.val_intCast (n:=4) k
  have u := t w k (by omega)
  have h : (4:ℤ) ∣ C8 n w - 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    unfold C8
    rw [area]
    push_cast
    exact sub_eq_zero.mpr u
  unfold C8 at *
  omega

theorem extra_factors {c t : ℤ} (h7 : (49:ℤ) ∣ c*t) (h2 : (4096:ℤ) ∣ c*t)
    (r7 : ¬ (7:ℤ) ∣ c) (r2 : c%4 = 2) :
    (49:ℤ) ∣ t ∧ (2048:ℤ) ∣ t := by
  have aux7 : ∀ i : ℕ, i < 49 → i%7 ≠ 0 → Nat.gcd 49 i = 1 := by
    intro i hi
    exact (by decide +kernel : ∀ j : Fin 49, j.val%7 ≠ 0 → Nat.gcd 49 j.val = 1) ⟨i,hi⟩
  have hcop7 : IsCoprime (49:ℤ) c := by
    have hg : Int.gcd 49 (c%49) = 1 := by
      change Nat.gcd 49 (c%49).natAbs = 1
      apply aux7 <;> omega
    obtain ⟨a,b,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
    refine ⟨a-b*(c/49),b,?_⟩
    rw [Int.emod_def] at h
    linear_combination h
  have hcop : IsCoprime (2:ℤ) (c/2) := by
    refine ⟨-(c/4),1,?_⟩
    omega
  have hcop2 : IsCoprime (2048:ℤ) (c/2) := hcop.pow_left (m:=11)
  refine ⟨Int.dvd_of_dvd_mul_right_of_gcd_one h7
    (Int.isCoprime_iff_gcd_eq_one.mp hcop7), ?_⟩
  apply Int.dvd_of_dvd_mul_right_of_gcd_one _ (Int.isCoprime_iff_gcd_eq_one.mp hcop2)
  obtain ⟨b,hb⟩ := h2
  refine ⟨b,?_⟩
  have eq : c=2*(c/2) := by omega
  rw [eq,mul_assoc] at hb
  omega

set_option maxHeartbeats 600000 in
theorem enhanced_bounds {t s : ℤ} (h : (3326400:ℤ) ∣ t)
    (h7 : (49:ℤ) ∣ t) (h2 : (2048:ℤ) ∣ t) (gap : 8*s = -13*t) (ne : t ≠ 0) :
    (745113600:ℤ) ∣ t ∧ (s < -1043601405 ∨ 1043601405 < s) ∧
    ((5:ℤ)^9 ∣ t → (58212000000000:ℤ) ∣ t ∧
      (s < -91410701551146 ∨ 91410701551146 < s)) := by
  have a := cop (by decide) h2 h7
  have b := cop (a:=2048*49) (b:=7425) (by decide) a
    (dvd_trans (by decide : (7425:ℤ) ∣ 3326400) h)
  refine ⟨b,?_,?_⟩
  · obtain ⟨j,hj⟩ := b
    clear h h7 h2 a
    omega
  intro f
  have d := cop (a:=2048*49*297) (b:=5^9) (by decide)
    (dvd_trans (by decide : (2048*49*297:ℤ) ∣ 2048*49*7425) b) f
  refine ⟨d,?_⟩
  obtain ⟨j,hj⟩ := d
  clear h h7 h2 a b f
  omega
end Core
