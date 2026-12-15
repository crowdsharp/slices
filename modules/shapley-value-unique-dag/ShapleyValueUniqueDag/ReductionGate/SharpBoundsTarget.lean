import ShapleyValueUniqueDag.Specs

open scoped Classical

namespace ShapleyValueUniqueDag.ReductionGate


theorem reduction_gate_ok : ShapleyValueUniqueDag.Specs.ReductionGateSpec := by
  intro twoAxioms uniqueness n hn
  have h := twoAxioms n hn
  exact ⟨h.1, h.2, uniqueness n hn⟩

end ShapleyValueUniqueDag.ReductionGate
