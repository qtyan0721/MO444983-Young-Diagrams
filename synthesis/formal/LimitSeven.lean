import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
set_option maxHeartbeats 5000000
namespace SevenBound

theorem two (z : ℤ) (h0 : 45 ∣ z) (h8 : 8 ∣ z)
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
    (h47 : 47 ∣ z)
    (h59 : 59 ∣ z)
    (h61 : 61 ∣ z)
    (bound : z.natAbs ≤ 4063232000000000000000) : z = 0 := by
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
  have c47 : IsCoprime (1188662315277448440:ℤ) 47 := ⟨44,-1112790252600164497,by norm_num⟩
  have g47 : 55867128818040076680 ∣ z := c47.mul_dvd g53 h47
  have c59 : IsCoprime (55867128818040076680:ℤ) 59 := ⟨22,-20831810745709859101,by norm_num⟩
  have g59 : 3296160600264364524120 ∣ z := c59.mul_dvd g47 h59
  have c61 : IsCoprime (3296160600264364524120:ℤ) 61 := ⟨16,-864566714823439875179,by norm_num⟩
  have g61 : 201065796616126235971320 ∣ z := c61.mul_dvd g59 h61
  obtain ⟨k,rfl⟩ := g61
  have eq : k = 0 := by
    revert bound
    exact fun h => (show ∀ x : ℤ, (201065796616126235971320*x).natAbs ≤ 4063232000000000000000 → x = 0 from by intro x hx; omega) k h
  rw [eq,mul_zero]
#print axioms two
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
    (h67 : 67 ∣ z)
    (h73 : 73 ∣ z)
    (bound : z.natAbs ≤ 4063232000000000000000) : z = 0 := by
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
  have c67 : IsCoprime (1188662315277448440:ℤ) 67 := ⟨26,-461271943241994917,by norm_num⟩
  have g67 : 79640375123589045480 ∣ z := c67.mul_dvd g53 h67
  have c73 : IsCoprime (79640375123589045480:ℤ) 73 := ⟨36,-39274705540400077223,by norm_num⟩
  have g73 : 5813747384022000320040 ∣ z := c73.mul_dvd g67 h73
  obtain ⟨k,rfl⟩ := g73
  have eq : k = 0 := by
    revert bound
    exact fun h => (show ∀ x : ℤ, (5813747384022000320040*x).natAbs ≤ 4063232000000000000000 → x = 0 from by intro x hx; omega) k h
  rw [eq,mul_zero]
#print axioms three
end SevenBound
