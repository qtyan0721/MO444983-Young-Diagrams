import ChargeMoments

/-! Orientation and height obstructions from a reconstructed residue distribution.
P1 is aligned over the integers. The hypothesis at p is the signed equality
of the odd content moments modulo p. -/
namespace ChargeMoments

theorem align {p : ℕ} [Fact p.Prime] (hp : 2 < p) {x a b : ℤ}
    (h : (x:ZMod p) = -x ∧ (a:ZMod p) = -b ∨ (a:ZMod p) = b) :
    ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ a+b) ∨ (p:ℤ) ∣ a-b := by
  rcases h with ⟨hx,hab⟩|hab
  · have h2 : (2:ZMod p) ≠ 0 := by
      intro e
      have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
      exact (not_le.mpr hp) (Nat.le_of_dvd (by decide) hdiv)
    have e : 2*(x:ZMod p)=0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hx
    refine Or.inl ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp
      ((mul_eq_zero.mp e).resolve_left h2), ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_add, ← eq_neg_iff_add_eq_zero]
    exact hab
  · apply Or.inr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub, sub_eq_zero]
    exact hab

theorem eleven {x a b : ℤ}
    (h : (x:ZMod 11) = -x ∧ (a:ZMod 11) = -b ∨ (a:ZMod 11) = b) :
    (11:ℤ) ∣ x*(a-b) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rcases align (p:=11) (x:=x) (a:=a) (b:=b) (by decide) h with h|h
  · exact dvd_mul_of_dvd_left h.1 _
  · exact dvd_mul_of_dvd_right h _

theorem strengthen {t : ℤ} (he : (11:ℤ) ∣ t) :
    ((18900:ℤ) ∣ t → (207900:ℤ) ∣ t) ∧
    ((302400:ℤ) ∣ t → (3326400:ℤ) ∣ t) ∧
    ((302400:ℤ) ∣ t → (5:ℤ)^9 ∣ t → (259875000000:ℤ) ∣ t) := by
  refine ⟨fun h => Core.cop (a:=18900) (by decide) h he,
    fun h => Core.cop (a:=302400) (by decide) h he, ?_⟩
  intro h hf
  have d : (12096:ℤ) ∣ t := dvd_trans (by decide : (12096:ℤ) ∣ 302400) h
  exact Core.cop (a:=12096*11) (b:=5^9) (by decide) (Core.cop (by decide) d he) hf

theorem excludes_small {t s : ℤ} (h : (259875000000:ℤ) ∣ t)
    (gap : 8*s = -13*t) (lo : -403917357217 ≤ s) (hi : s ≤ 403917357217) :
    t = 0 := by
  obtain ⟨k,hk⟩ := h
  omega
end ChargeMoments
