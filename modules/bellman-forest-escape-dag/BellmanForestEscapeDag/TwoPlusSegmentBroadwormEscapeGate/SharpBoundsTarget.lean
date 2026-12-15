import BellmanForestEscapeDag.Specs

open scoped Classical

namespace BellmanForestEscapeDag.TwoPlusSegmentBroadwormEscapeGate


theorem broadworm_22782_gate_ok : BellmanForestEscapeDag.Specs.TwoPlusSegmentBroadwormEscapeGateSpec := by
  intro hshort _ htrans htail m w hwidth
  have hm : 2 ≤ m := by
    by_contra! hh
    exact hshort m w (by omega) hwidth
  let w₀ : Fin (m + 1) → Fin 2 → ℝ := fun i a => w i a - w 0 a
  have ht : (Specs.CurveDirectionalWidthAtLeastOne w ↔ Specs.CurveDirectionalWidthAtLeastOne w₀) ∧
      Specs.PolygonalLength w = Specs.PolygonalLength w₀ := htrans m w
  rw [ht.2]
  exact htail m w₀ hm (by simp [w₀]) (by simp [w₀]) (ht.1.mp hwidth)

end BellmanForestEscapeDag.TwoPlusSegmentBroadwormEscapeGate
