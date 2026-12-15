import PlunneckeRuzsaDag.Specs

open scoped Classical

namespace PlunneckeRuzsaDag.ReductionGate


theorem reduction_gate_ok : PlunneckeRuzsaDag.Specs.ReductionGateSpec := by
  intro triangle difference
  exact ⟨triangle, difference⟩

end PlunneckeRuzsaDag.ReductionGate
