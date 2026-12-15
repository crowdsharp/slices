import BehzadVizingTotalDag.Specs

open scoped Classical

namespace BehzadVizingTotalDag.FourVerticesDeltaTwoPlusTotalGate


theorem four_vertices_delta_two_total_gate_ok : BehzadVizingTotalDag.Specs.FourVerticesDeltaTwoPlusTotalGateSpec := by
  intro hzero hone hsmall htail n Δ adj hlo hsym hdeg
  change Specs.HasValidTotalColoring n Δ adj
  by_cases hn : n ≤ 3
  · exact hsmall n Δ adj hn hlo hsym hdeg
  by_cases hΔ : 2 ≤ Δ
  · exact htail n Δ adj (by omega) hΔ hlo hsym hdeg
  have hs : Δ = 0 ∨ Δ = 1 := by omega
  rcases hs with rfl | rfl
  · exact hzero n adj hdeg
  · exact hone n adj hlo hsym hdeg

end BehzadVizingTotalDag.FourVerticesDeltaTwoPlusTotalGate
