import ThomassenLineGraphDag.Specs

namespace ThomassenLineGraphDag.EdgeCounts15PlusThomassenLineGraphGate

theorem m15_plus_thomassen_lg_gate_ok : Specs.EdgeCounts15PlusThomassenLineGraphGateSpec := by
  intro small middle large m hm E hcard hinj hconn
  by_cases h₈ : m ≤ 8
  · exact small hm E h₈ hcard hinj hconn
  by_cases h₁₄ : m ≤ 14
  · exact middle hm E (by omega) h₁₄ hcard hinj hconn
  exact large (by omega) E hcard hinj hconn

#print axioms m15_plus_thomassen_lg_gate_ok
end ThomassenLineGraphDag.EdgeCounts15PlusThomassenLineGraphGate
