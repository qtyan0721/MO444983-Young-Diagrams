namespace MO444983.Witness

-- Twice each radius, before scaling by the common odd integer t.
def u (j : Nat) (a b c d : Int) :=
  a^j + b^j - (-c)^j - (-d)^j

def A (j : Nat) := u j 49 3 39 21
def B (j : Nat) := u j 47 13 43 9

theorem moments :
    A 1 = B 1 ∧ A 2 = B 2 ∧ A 3 = B 3 ∧ A 5 = B 5 ∧
    A 1 = 112 ∧ A 2 = 448 ∧
    A 4 - B 4 = 1774080 ∧ A 7 - B 7 = 38745907200 := by
  decide +kernel

theorem obstruction (t : Int) (ht : 1 ≤ t) :
    0 < t^6*(43243200*t-24837120) := by
  have ht' : 0 < t := by omega
  exact Int.mul_pos (Int.pow_pos ht') (by omega)

#print axioms moments
#print axioms obstruction
end MO444983.Witness
