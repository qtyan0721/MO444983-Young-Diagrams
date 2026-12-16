import Std
namespace TwoDirections
/-- The arithmetic part of section 8. The exceptional equalities after
    bounding the multiples of p are explicit hypotheses. -/
theorem resonance (p k u v K : Nat) (hu : 2 ≤ u) (hv : v ≤ K)
    (he : ∃ t : Nat, u = 2*t) (hp : 4*k < p)
    (hz : p = 2*(u+v)+1)
    (halt : v = u+2 ∨ 4*v+u+4 = 2*p) :
    v = u+2 ∧ p = 4*u+5 ∧ p%8 = 5 ∧ k-1 ≤ u ∧ u ≤ K-2 := by
  obtain ⟨t, ht⟩ := he
  omega
#print axioms resonance
end TwoDirections
