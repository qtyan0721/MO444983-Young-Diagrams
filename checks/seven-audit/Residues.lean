import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
-- The product up to 53 follows LimitSeven.lean, MO444983 Seven_Pade.
namespace ResidueAudit
set_option maxHeartbeats 2000000

lemma pick (z p a : ℤ) (h : p ∣ z ∨ p ∣ z-a) :
    ∃ b t : ℤ, (b=0 ∨ b=a) ∧ z-b=p*t := by
  rcases h with ⟨t,ht⟩|⟨t,ht⟩
  · exact ⟨0,t,Or.inl rfl,by simpa using ht⟩
  · exact ⟨a,t,Or.inr rfl,ht⟩

theorem three (z : ℤ) (h0 : 45 ∣ z) (h8 : 8 ∣ z)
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
    (h59 : 59 ∣ z ∨ 59 ∣ z-32)
    (h61 : 61 ∣ z ∨ 61 ∣ z-45)
    (bound : z.natAbs < 6815789715800889354960) : z = 0 := by
  have t : 360 ∣ z := (show IsCoprime (45:ℤ) 8 from ⟨5,-28,by norm_num⟩).mul_dvd h0 h8
  have c11 : IsCoprime (360:ℤ) 11 := ⟨7,-229,by norm_num⟩
  have g11 : 3960 ∣ z := c11.mul_dvd t h11
  have c13 : IsCoprime (3960:ℤ) 13 := ⟨5,-1523,by norm_num⟩
  have g13 : 51480 ∣ z := c13.mul_dvd g11 h13
  have c17 : IsCoprime (51480:ℤ) 17 := ⟨13,-39367,by norm_num⟩
  have g17 : 875160 ∣ z := c17.mul_dvd g13 h17
  have c19 : IsCoprime (875160:ℤ) 19 := ⟨1,-46061,by norm_num⟩
  have g19 : 16628040 ∣ z := c19.mul_dvd g17 h19
  have c23 : IsCoprime (16628040:ℤ) 23 := ⟨4,-2891833,by norm_num⟩
  have g23 : 382444920 ∣ z := c23.mul_dvd g19 h23
  have c29 : IsCoprime (382444920:ℤ) 29 := ⟨7,-92314291,by norm_num⟩
  have g29 : 11090902680 ∣ z := c29.mul_dvd g23 h29
  have c31 : IsCoprime (11090902680:ℤ) 31 := ⟨26,-9302047409,by norm_num⟩
  have g31 : 343817983080 ∣ z := c31.mul_dvd g29 h31
  have c37 : IsCoprime (343817983080:ℤ) 37 := ⟨25,-232309448027,by norm_num⟩
  have g37 : 12721265373960 ∣ z := c37.mul_dvd g31 h37
  have c41 : IsCoprime (12721265373960:ℤ) 41 := ⟨28,-8687693426119,by norm_num⟩
  have g41 : 521571880332360 ∣ z := c41.mul_dvd g37 h41
  have c43 : IsCoprime (521571880332360:ℤ) 43 := ⟨28,-339628201146653,by norm_num⟩
  have g43 : 22427590854291480 ∣ z := c43.mul_dvd g41 h43
  have c53 : IsCoprime (22427590854291480:ℤ) 53 := ⟨46,-19465456213158643,by norm_num⟩
  have g53 : 1188662315277448440 ∣ z := c53.mul_dvd g43 h53
  obtain ⟨a,i,ha,hi⟩ := pick z 47 15 h47
  obtain ⟨b,j,hb,hj⟩ := pick z 59 32 h59
  obtain ⟨c,l,hc,hl⟩ := pick z 61 45 h61
  obtain ⟨k,rfl⟩ := g53
  have small : -5734 < k ∧ k < 5734 := by omega
  let t := 1190953163886580103*k - 26*i - 11*j - 16*l
  have crt : k + 169153*t = 93574*a + 31537*b + 44368*c := by
    unfold t
    linear_combination 93574*hi + 31537*hj + 44368*hl
  have zero : k = 0 := by
    clear hi hj hl bound
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> omega
  rw [zero,mul_zero]

#print axioms three
end ResidueAudit
