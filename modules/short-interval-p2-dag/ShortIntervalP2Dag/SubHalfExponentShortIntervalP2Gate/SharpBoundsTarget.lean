import ShortIntervalP2Dag.Specs

open scoped Classical

namespace ShortIntervalP2Dag.SubHalfExponentShortIntervalP2Gate


theorem sub_half_short_p2_gate_ok : ShortIntervalP2Dag.Specs.SubHalfExponentShortIntervalP2GateSpec := by
  intro _ _ hhalf hsmall ε hε
  by_cases h : (1 / 2 : ℝ) ≤ ε
  · exact hhalf ε h
  · exact hsmall ε hε (lt_of_not_ge h)

end ShortIntervalP2Dag.SubHalfExponentShortIntervalP2Gate
