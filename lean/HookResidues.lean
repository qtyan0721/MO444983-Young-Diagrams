import CoreRecovery
import Mathlib.FieldTheory.Finite.Basic
/-!
# Hook residues determined by the deletion census (MO 444983)
We use the bead-hole description of hook lengths from CoreRecovery.
The prime-divisibility counts and Fermat moments below are unconditional
for Young diagrams of the same size and the same full census.
The application to the first discrepancy takes its moment identity as input.
Developed by Codex (GPT-6) with research direction from @qtyan0721.
-/
noncomputable section
namespace Core
open Finset
variable {h p : ℕ} {x c : Vec h}

def hits (p : ℕ) (x : Vec h) : ℕ :=
  ∑ j, ∑ a ∈ holes x j, if x j % p = a % p then 1 else 0

def pairs (p : ℕ) (x : Vec h) : ℕ :=
  ∑ j, ∑ i ∈ Iio j, if x j % p = x i % p then 1 else 0

lemma slots (hp : 0 < p) (b : ℕ) :
    (∑ a ∈ range b, if b % p = a % p then 1 else 0) = b / p := by
  rw [← card_filter]
  nth_rw 1 [← card_range (b / p)]
  symm
  apply card_bij (fun k _ => b%p+p*k)
  · intro k hk
    have hh := Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.mod_add_div b p; omega),
      by rw [Nat.add_mul_mod_self_left, Nat.mod_mod]⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel hij)
  · intro a ha
    obtain ⟨lt,eq⟩ := mem_filter.mp ha
    have y : b%p + p*(a/p) = a := by rw [eq,Nat.mod_add_div]
    have lt' := mem_range.mp lt
    exact ⟨a/p,mem_range.mpr (by
      by_contra! hg
      have := Nat.mul_le_mul_left p hg
      have := Nat.mod_add_div b p
      omega),y⟩

lemma count_slots (hp : 0 < p) (hx : StrictMono x) :
    hits p x + pairs p x = ∑ i, x i / p := by
  unfold hits pairs
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have sub : (Iio j).image x ⊆ range (x j) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hx (mem_Iio.mp hi))
  have d := sum_sdiff (f:=fun a => if x j % p = a % p then 1 else (0:ℕ)) sub
  rw [sum_image hx.injective.injOn,slots hp] at d
  exact d

lemma pair_double (p : ℕ) (x : Vec h) :
    pairs p x + pairs p x =
      ∑ j, ∑ i, if i ≠ j ∧ x j % p = x i % p then 1 else 0 := by
  have ha : pairs p x = ∑ j, ∑ i, if i < j ∧ x j % p = x i % p then 1 else 0 := by
    unfold pairs
    apply sum_congr rfl
    intro j _
    rw [show Iio j = univ.filter (fun i => i < j) by ext; simp,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hlt : i < j <;> simp [hlt]
  rw [ha]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i j with lt|eq|gt
  · simp [lt,lt.ne,not_lt_of_ge lt.le]
  · simp [eq]
  · simp [gt,gt.ne',not_lt_of_ge gt.le,eq_comm]

lemma match_data (hm : Match p x c) :
    pairs p x = pairs p c ∧ (∑ i, x i % p) = ∑ i, c i % p := by
  obtain ⟨σ,hσ⟩ := hm
  have e (i) : x (σ i) % p = c i % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hσ i)
  constructor
  · suffices hh : pairs p x + pairs p x = pairs p c + pairs p c by omega
    rw [pair_double,pair_double]
    symm
    apply sum_equiv σ (by simp)
    intro j _
    apply sum_equiv σ (by simp)
    intro i _
    simp only [e,ne_eq,σ.injective.eq_iff]
  · symm
    exact sum_equiv σ (by simp) (fun i _ => (e i).symm)

lemma packed_hits (hc : StrictMono c) (pack : Packed p c) : hits p c = 0 := by
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro a ha
  obtain ⟨lt,miss⟩ := mem_sdiff.mp ha
  apply if_neg
  intro eq
  obtain ⟨i,hi⟩ := pack j a (mem_range.mp lt)
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr eq)
  exact miss (mem_image.mpr ⟨i,mem_Iio.mpr (hc.lt_iff_lt.mp (hi ▸ mem_range.mp lt)),hi⟩)

lemma split_mass (hp : 0 < p) (hx : StrictMono x) :
    mass x = (∑ i, x i % p) + p*(hits p x + pairs p x) := by
  rw [count_slots hp hx,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (Nat.mod_add_div _ _).symm

theorem core_weight (hp : 0 < p) (hx : StrictMono x) (hc : IsCore p x c) :
    mass x = mass c + p * hits p x := by
  obtain ⟨a,b⟩ := match_data hc.2.2
  rw [split_mass hp hx,split_mass hp hc.1,packed_hits hc.1 hc.2.1,a,b]
  ring

def moment (x : Vec h) (k : ℕ) : ℤ :=
  ∑ j, ∑ a ∈ holes x j, ((x j:ℤ) - a)^k

lemma hole_count (hx : StrictMono x) : (∑ j, (holes x j).card) = area x := by
  have e : (∑ j, (holes x j).card) + mass (base h) = mass x := by
    unfold mass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have sub : (Iio j).image x ⊆ range (x j) := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (hx (mem_Iio.mp hi))
    simpa [holes,base,card_image_of_injective _ hx.injective] using
      card_sdiff_add_card_eq_card sub
  unfold area
  omega

variable [Fact p.Prime]

lemma fermat_moment (hx : StrictMono x) {k : ℕ} (hk : 0 < k) (hpk : p-1 ∣ k) :
    (moment x k : ZMod p) + (hits p x : ZMod p) = (area x : ZMod p) := by
  rw [← hole_count hx]
  unfold moment hits
  push_cast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_add_distrib, show ((holes x j).card : ZMod p) = ∑ _a ∈ holes x j, (1 : ZMod p) by simp]
  apply sum_congr rfl
  intro a _
  have e : (x j : ZMod p) = (a : ZMod p) ↔ x j % p = a % p :=
    ZMod.natCast_eq_natCast_iff _ _ _
  by_cases hh : x j % p = a % p
  · simp [hh,e.mpr hh,zero_pow hk.ne']
  · have hn : (x j : ZMod p) - a ≠ 0 := sub_ne_zero.mpr (mt e.mp hh)
    obtain ⟨m,rfl⟩ := hpk
    simp [hh,pow_mul,ZMod.pow_card_sub_one_eq_one hn]

theorem census_hits (p : ℕ) [Fact p.Prime] {D E : YoungDiagram}
    (hd : D.colLen 0 ≤ h) (he : E.colLen 0 ≤ h) (size : D.cells.card = E.cells.card)
    (same : ∀ k ≤ D.cells.card, census D k = census E k) :
    hits p (beads h D) = hits p (beads h E) := by
  obtain ⟨C,hc⟩ := diagram_core_exists p D hd
  obtain ⟨K,hk⟩ := diagram_core_exists p E he
  have e := prime_core_area hd he size same hc hk
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have a := core_weight hp (strict h D) hc.2
  have b := core_weight hp (strict h E) hk.2
  rw [area_eq _ (strict h D),area_eq _ (strict h C),area_beads D hd,
    area_beads C hc.1,size,e] at a
  rw [area_eq _ (strict h E),area_eq _ (strict h K),area_beads E he,
    area_beads K hk.1] at b
  exact Nat.eq_of_mul_eq_mul_left hp (by omega)

/-- Equal deletion sequences force congruent hook moments for every prime
whose predecessor divides the exponent. -/
theorem census_moment (p : ℕ) [Fact p.Prime] {D E : YoungDiagram}
    (hd : D.colLen 0 ≤ h) (he : E.colLen 0 ≤ h) (size : D.cells.card = E.cells.card)
    (same : ∀ k ≤ D.cells.card, census D k = census E k)
    (k : ℕ) (hk : 0 < k) (hpk : p-1 ∣ k) :
    (p:ℤ) ∣ moment (beads h E) k - moment (beads h D) k := by
  have a := fermat_moment (strict h D) hk hpk
  have b := fermat_moment (strict h E) hk hpk
  rw [area_beads D hd,size,census_hits p hd he size same] at a
  rw [area_beads E he] at b
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [Int.cast_sub,sub_eq_zero]
  exact add_right_cancel (b.trans a.symm)

theorem seven_obstruction {D E : YoungDiagram} {x z : ℤ}
    (hd : D.colLen 0 ≤ h) (he : E.colLen 0 ≤ h) (size : D.cells.card = E.cells.card)
    (same : ∀ k ≤ D.cells.card, census D k = census E k)
    (gap : moment (beads h E) 6 - moment (beads h D) 6 = -104*(x*z)) :
    (7:ℤ) ∣ x*z := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have d := census_moment 7 hd he size same 6 (by decide) (by decide)
  rw [gap] at d
  omega
end Core
