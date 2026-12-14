import RibbonAudit
namespace Ribbon
/- The following five polynomials are exported by export8.py from audit.py.
The theorem is about the polynomials. The link to g is proved on paper. -/
def b3 (D : Seq) : ℚ :=
  (7/4) * (D 1) +
  (-5/2) * (D 1) ^ 2 +
  (2/3) * (D 1) ^ 3 +
  (1/3) * (D 3)

def b4 (D : Seq) : ℚ :=
  (-9/2) * (D 1) +
  (15/2) * (D 1) ^ 2 +
  (-3) * (D 1) ^ 3 +
  (5/12) * (D 1) ^ 4 +
  (1/4) * (D 2 ^ 2) +
  (-2) * (D 3) +
  (1/3) * (D 1) * (D 3)

def b5 (D : Seq) : ℚ :=
  (249/16) * (D 1) +
  (-113/4) * (D 1) ^ 2 +
  (40/3) * (D 1) ^ 3 +
  (-8/3) * (D 1) ^ 4 +
  (13/60) * (D 1) ^ 5 +
  (-3/2) * (D 2 ^ 2) +
  (1/4) * (D 1) * (D 2 ^ 2) +
  (67/6) * (D 3) +
  (-13/3) * (D 1) * (D 3) +
  (1/3) * (D 1) ^ 2 * (D 3) +
  (1/5) * (D 5)

def b7 (D : Seq) : ℚ :=
  (23535/64) * (D 1) +
  (-23451/32) * (D 1) ^ 2 +
  (9451/24) * (D 1) ^ 3 +
  (-2341/24) * (D 1) ^ 4 +
  (671/48) * (D 1) ^ 5 +
  (-47/40) * (D 1) ^ 6 +
  (29/630) * (D 1) ^ 7 +
  (-83) * (D 2 ^ 2) +
  (439/16) * (D 1) * (D 2 ^ 2) +
  (-25/8) * (D 1) ^ 2 * (D 2 ^ 2) +
  (1/6) * (D 1) ^ 3 * (D 2 ^ 2) +
  (21859/48) * (D 3) +
  (-3493/12) * (D 1) * (D 3) +
  (691/12) * (D 1) ^ 2 * (D 3) +
  (-29/6) * (D 1) ^ 3 * (D 3) +
  (5/36) * (D 1) ^ 4 * (D 3) +
  (1/12) * (D 2 ^ 2) * (D 3) +
  (-13/6) * (D 3) ^ 2 +
  (2/9) * (D 1) * (D 3) ^ 2 +
  (-2) * (D 2 * D 4) +
  (137/4) * (D 5) +
  (-26/5) * (D 1) * (D 5) +
  (1/5) * (D 1) ^ 2 * (D 5) +
  (1/7) * (D 7)

def b8 (D : Seq) : ℚ :=
  (-37485/16) * (D 1) +
  (77007/16) * (D 1) ^ 2 +
  (-64039/24) * (D 1) ^ 3 +
  (65525/96) * (D 1) ^ 4 +
  (-2501/24) * (D 1) ^ 5 +
  (1867/180) * (D 1) ^ 6 +
  (-23/36) * (D 1) ^ 7 +
  (191/10080) * (D 1) ^ 8 +
  (23145/32) * (D 2 ^ 2) +
  (-2261/8) * (D 1) * (D 2 ^ 2) +
  (305/8) * (D 1) ^ 2 * (D 2 ^ 2) +
  (-11/4) * (D 1) ^ 3 * (D 2 ^ 2) +
  (5/48) * (D 1) ^ 4 * (D 2 ^ 2) +
  (1/32) * (D 2 ^ 2) * (D 2 ^ 2) +
  (-41293/12) * (D 3) +
  (59101/24) * (D 1) * (D 3) +
  (-3433/6) * (D 1) ^ 2 * (D 3) +
  (2279/36) * (D 1) ^ 3 * (D 3) +
  (-32/9) * (D 1) ^ 4 * (D 3) +
  (13/180) * (D 1) ^ 5 * (D 3) +
  (-3/2) * (D 2 ^ 2) * (D 3) +
  (1/12) * (D 1) * (D 2 ^ 2) * (D 3) +
  (218/9) * (D 3) ^ 2 +
  (-73/18) * (D 1) * (D 3) ^ 2 +
  (2/9) * (D 1) ^ 2 * (D 3) ^ 2 +
  (283/8) * (D 2 * D 4) +
  (-3) * (D 2 * D 4) * (D 1) +
  (1/8) * (D 4) ^ 2 +
  (-371) * (D 5) +
  (408/5) * (D 1) * (D 5) +
  (-11/2) * (D 1) ^ 2 * (D 5) +
  (2/15) * (D 1) ^ 3 * (D 5) +
  (1/15) * (D 3) * (D 5) +
  (-4) * (D 7) +
  (1/7) * (D 1) * (D 7)

def FiveEqual (D E : Seq) : Prop :=
  D 1 = E 1 ∧ b3 D=b3 E ∧ b4 D=b4 E ∧ b5 D=b5 E ∧ b7 D=b7 E ∧ b8 D=b8 E

theorem extract8 {D E : Seq} (h : FiveEqual D E) :
    Tests (fun _ => 165) D E 0 := by
  obtain ⟨n,a,b,c,d,e⟩ := h
  unfold b3 at a
  rw [n] at a
  have m : D 3 = E 3 := by linarith only [a]
  unfold b4 at b
  rw [n,m] at b
  have sq : D 2 ^ 2 = E 2 ^ 2 := by linarith only [b]
  unfold b5 at c
  rw [n,m,sq] at c
  have v : D 5 = E 5 := by linarith only [c]
  unfold b7 at d
  rw [n,m,sq,v] at d
  have mix : D 7 - 14*(D 2*D 4) = E 7 - 14*(E 2*E 4) := by linarith only [d]
  refine ⟨?_,sq,?_,?_⟩
  · intro i hi
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl
    · exact n
    · exact m
    · exact v
  · norm_num [J,R]
    linarith only [mix]
  · unfold b8 at e
    rw [n,m,sq,v] at e
    norm_num [R]
    rw [n]
    have z := congrArg (E 1 * ·) mix
    linarith only [e,mix,z]

theorem two_levels_eight {D E F G : YoungDiagram} {a b : ℚ} {l : ℕ}
    (hl : 0 < l) (hf : Strip D F l a) (hg : Strip E G l b)
    (lo : FiveEqual (U D) (U E)) (hi : FiveEqual (U F) (U G)) :
    U D 7 = U E 7 ∧ U F 7 = U G 7 :=
  preserve_gap_impossible hl hf hg (extract8 lo) (extract8 hi)

#print axioms extract8
#print axioms two_levels_eight
end Ribbon
