import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas
namespace Seven
theorem signs (m3 m4 m5 m6 h a b c : ℚ)
    (hn : h < 0) (ha : 0 < a) (hb : 0 < b) (hab : b < a^2) (hc : c < a*b)
    (k : m4 = h*m3) (s : 0 < m4-a*m3)
    (u : 0 < m5-a*m4+b*m3) (v : 0 < m6-a*m5+b*m4-c*m3) :
    m3 < 0 ∧ 0 < m4 ∧ 0 < m5 ∧ 0 < m6 := by
  have h3 : m3 < 0 := by
    by_contra! ht
    have ht' := mul_nonpos_of_nonpos_of_nonneg hn.le ht
    have ht'' := mul_nonneg ha.le ht
    linarith
  have h4 : 0 < m4 := k.symm ▸ mul_pos_of_neg_of_neg hn h3
  have h5 : 0 < m5 := by
    linarith [mul_pos ha h4, mul_neg_of_pos_of_neg hb h3]
  refine ⟨h3,h4,h5,?_⟩
  linarith [mul_pos ha u, mul_pos (sub_pos.mpr hab) h4,
    mul_pos_of_neg_of_neg (sub_neg.mpr hc) h3]
#print axioms signs
end Seven
