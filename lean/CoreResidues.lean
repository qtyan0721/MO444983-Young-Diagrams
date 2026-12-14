import CoreRecovery
/-!
The whole normalized deletion vector, padded with zeros, passes to the
p-core modulo p. In particular, one can compare the vectors of the cores
without knowing the full diagrams. This is stronger than equality of areas.
-/
namespace Core

variable {p h : ℕ} [Fact p.Prime]

theorem on_core {D C : YoungDiagram} (hd : D.colLen 0 ≤ h) (hc : DiagramCore p h D C)
    (k : ℕ) (hk : k ≤ C.cells.card) : (B D k : ZMod p) = B C k := by
  rw [normalized D hd _ (hk.trans (core_le hd hc)),normalized C hc.1 _ hk]
  exact transfer _ _ (strict h D) hc.2.2.2 _

theorem same_core_observations {D E C K : YoungDiagram}
    (hd : D.colLen 0 ≤ h) (he : E.colLen 0 ≤ h) (size : D.cells.card = E.cells.card)
    (same : ∀ k ≤ D.cells.card, census D k = census E k)
    (hc : DiagramCore p h D C) (hk : DiagramCore p h E K) :
    C.cells.card = K.cells.card ∧ ∀ k ≤ C.cells.card, (B C k : ZMod p) = B K k := by
  have e := prime_core_area hd he size same hc hk
  refine ⟨e,?_⟩
  intro k h
  rw [← on_core hd hc k h, ← on_core he hk k (h.trans e.le)]
  unfold B
  rw [same _ (Nat.sub_le _ _), same _ le_rfl, size]

/-- A sufficient finite injectivity test at any specified packed area. -/
theorem filter_by_core {D E C K : YoungDiagram}
    (hd : D.colLen 0 ≤ h) (he : E.colLen 0 ≤ h) (size : D.cells.card = E.cells.card)
    (same : ∀ k ≤ D.cells.card, census D k = census E k)
    (hc : DiagramCore p h D C) (hk : DiagramCore p h E K)
    (separates : ∀ T : YoungDiagram, T.colLen 0 ≤ h → Packed p (beads h T) →
      C.cells.card = T.cells.card → (∀ k ≤ C.cells.card, (B C k : ZMod p) = B T k) →
      T = C ∨ T = C.transpose) : K = C ∨ K = C.transpose := by
  obtain ⟨e,f⟩ := same_core_observations hd he size same hc hk
  exact separates K hk.1 hk.2.2.1 e f

end Core
