import HookResidues
import Mathlib.Tactic.LinearCombination

/-! Further necessary conditions on the mixed discrepancy when odd hooks
agree. These implications use the hook identities as explicit inputs. -/
noncomputable section
namespace Core
open Finset

variable {h : ℕ}
def weighted (x : Vec h) (f : ℤ → ℤ) : ℤ :=
  ∑ j, ∑ a ∈ holes x j, f ((x j:ℤ) - a)

def chi5 (a : ℤ) : ℤ :=
  if a%5 = 0 then 0 else if a%5=1 ∨ a%5=4 then 1 else -1

def oddPart (a : ℤ) : ℤ :=
  if a%2 = 0 then 0 else a^6-20*a^4+64*a^2

def zero3 (a : ℤ) : ℤ := if a%3=0 then 1 else 0

lemma count3 (x : Vec h) : weighted x zero3 = hits 3 x := by
  unfold weighted hits zero3
  push_cast
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  by_cases e : x j%3=a%3
  · simp [e,show ((x j:ℤ)-a)%3=0 by omega]
  · simp [e,show ((x j:ℤ)-a)%3≠0 by omega]

lemma p3 (a : ℤ) : 27 ∣ 40*zero3 a - (40 - 54*a^2 + 15*a^4 - a^6) := by
  have test : ∀ t : ZMod 27, 40*(if t.val%3=0 then 1 else 0) =
       40 - 54*t^2 + 15*t^4 - t^6 := by decide +kernel
  have m : ((a : ZMod 27).val % 3 = 0) ↔ a%3 = 0 := by
    have := ZMod.val_intCast (n:=27) a
    omega
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp
  simp only [zero3, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, apply_ite Int.cast, Int.cast_one, Int.cast_zero]
  exact sub_eq_zero.mpr (by simpa only [m] using test a)

lemma p5 (a : ℤ) : 25 ∣ 36*chi5 a - (0 - (-59)*a^2 + (-25)*a^4 - (-2)*a^6) := by
  have test : ∀ t : ZMod 25, 36*(if t.val%5=0 then 0 else if t.val%5=1 ∨ t.val%5=4 then 1 else -1) =
       0 - (-59)*t^2 + (-25)*t^4 - (-2)*t^6 := by decide +kernel
  have m : ∀ i : ℕ, ((a : ZMod 25).val % 5 = i) ↔ a%5 = i := by
    intro i
    have := ZMod.val_intCast (n:=25) a
    omega
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp
  simp only [chi5, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, apply_ite Int.cast, Int.cast_one, Int.cast_neg, Int.cast_zero]
  exact sub_eq_zero.mpr (by simpa only [m, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using test a)

lemma p2 (a : ℤ) : 512 ∣ 1*oddPart a - (0 - (-64)*a^2 + (-20)*a^4 - (-1)*a^6) := by
  by_cases e : a%2=0
  · obtain ⟨t,ht⟩ : (2:ℤ) ∣ a := by omega
    have d : (8:ℤ) ∣ t^6-5*t^4+4*t^2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
      push_cast
      exact (by decide +kernel : ∀ u : ZMod 8, u^6-5*u^4+4*u^2=0) t
    obtain ⟨k,hk⟩ := d
    refine ⟨-k,?_⟩
    rw [oddPart,if_pos e,ht]
    linear_combination -64*hk
  · rw [oddPart,if_neg e]
    refine ⟨0,?_⟩
    ring

lemma point_sum (x : Vec h) (f : ℤ → ℤ) (m d b u v w : ℤ)
    (pt : ∀ a, m ∣ d*f a - (b-u*a^2+v*a^4-w*a^6)) :
    m ∣ d*weighted x f - (b*(∑ j, (holes x j).card : ℕ) -
      u*moment x 2+v*moment x 4-w*moment x 6) := by
  unfold weighted moment
  rw [Nat.cast_sum]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply dvd_sum
  intro j _
  rw [show b*((holes x j).card : ℤ) = ∑ _a ∈ holes x j, b by simp [mul_comm]]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  exact dvd_sum fun a _ => pt _

theorem gap_congruence {x y : Vec h} (hx : StrictMono x) (hy : StrictMono y)
    (sz : area x = area y) (e2 : moment x 2 = moment y 2)
    (e4 : moment x 4 = moment y 4) (f : ℤ → ℤ) (ef : weighted x f = weighted y f)
    (m d b u v w : ℤ) (pt : ∀ a, m ∣ d*f a - (b-u*a^2+v*a^4-w*a^6)) :
    m ∣ w*(moment y 6-moment x 6) := by
  have e := dvd_sub (point_sum y f m d b u v w pt) (point_sum x f m d b u v w pt)
  rw [hole_count hx,hole_count hy,sz,ef,e2,e4] at e
  obtain ⟨k,hk⟩ := e
  refine ⟨k,?_⟩
  linear_combination hk

lemma cop {a b c : ℤ} (e : Int.gcd a b = 1) (h : a ∣ c) (k : b ∣ c) :
    a*b ∣ c := (Int.isCoprime_iff_gcd_eq_one.mpr e).mul_dvd h k

lemma sixtyfour {t : ℤ} (he : 512 ∣ (-1 : ℤ)*(-104*t)) : (64:ℤ) ∣ t := by
  obtain ⟨k,hk⟩ := he
  have h : 13*t=64*k := by omega
  exact Int.dvd_of_dvd_mul_right_of_gcd_one (show (64:ℤ) ∣ 13*t from ⟨k,h⟩) (by decide)

set_option maxHeartbeats 600000 in
/-- The first result needs neither an odd-hook hypothesis nor 5-core
orientation. The two refinements isolate exactly the extra assumptions. -/
theorem product_filter {D E : YoungDiagram} {x z : ℤ}
    (hd : D.colLen 0 ≤ h) (he : E.colLen 0 ≤ h) (size : D.cells.card = E.cells.card)
    (same : ∀ k ≤ D.cells.card, census D k = census E k)
    (e2 : moment (beads h D) 2 = moment (beads h E) 2)
    (e4 : moment (beads h D) 4 = moment (beads h E) 4)
    (gap : moment (beads h E) 6 - moment (beads h D) 6 = -104*(x*z))
    (hz : 12 ∣ z) :
    (3780:ℤ) ∣ x*z ∧
    (weighted (beads h D) chi5 = weighted (beads h E) chi5 →
      (18900:ℤ) ∣ x*z ∧
      (weighted (beads h D) oddPart = weighted (beads h E) oddPart →
        (302400:ℤ) ∣ x*z)) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have eq3 : weighted (beads h D) zero3 = weighted (beads h E) zero3 := by
    rw [count3,count3,census_hits 3 hd he size same]
  have aux := gap_congruence (strict h D) (strict h E)
    (by rw [area_beads D hd,area_beads E he,size]) e2 e4
  have h3 := aux zero3 eq3 27 40 40 54 15 1 (by simpa using p3)
  have h7 := seven_obstruction hd he size same gap
  have h12 : (12:ℤ) ∣ x*z := dvd_mul_of_dvd_right hz x
  have h5' : (5:ℤ) ∣ x*z := by
    have hh : (5:ℤ) ∣ (moment (beads h E) 6 - moment (beads h E) 2) -
        (moment (beads h D) 6 - moment (beads h D) 2) := by
      have one (y : Vec h) : (5:ℤ) ∣ moment y 6 - moment y 2 := by
        unfold moment
        rw [← sum_sub_distrib]
        apply dvd_sum
        intro j _
        rw [← sum_sub_distrib]
        apply dvd_sum
        intro a _
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
        push_cast
        exact (by decide +kernel : ∀ u : ZMod 5, u^6-u^2=0) _
      exact dvd_sub (one _) (one _)
    rw [e2,sub_sub_sub_cancel_right,gap] at hh
    exact Int.dvd_of_dvd_mul_right_of_gcd_one hh (by decide)
  rw [gap,one_mul] at h3
  have d27 : (27:ℤ) ∣ x*z := Int.dvd_of_dvd_mul_right_of_gcd_one h3 (by decide)
  have d4 : (4:ℤ) ∣ x*z := dvd_trans (by decide : (4:ℤ) ∣ 12) h12
  have d189 := cop (by decide) d27 h7
  refine ⟨cop (by decide) d189 (cop (by decide) d4 h5'), fun hχ => ?_⟩
  have d5 := aux chi5 hχ 25 36 0 (-59) (-25) (-2) p5
  rw [gap,← mul_assoc] at d5
  have d25 : (25:ℤ) ∣ x*z := Int.dvd_of_dvd_mul_right_of_gcd_one d5 (by decide)
  have d4725 := cop (by decide) d189 d25
  refine ⟨cop (by decide) d4725 d4, fun ho => ?_⟩
  have d2 := aux oddPart ho 512 1 0 (-64) (-20) (-1) p2
  rw [gap] at d2
  exact cop (by decide) d4725 (sixtyfour d2)
end Core
