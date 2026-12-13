import LoomisWhitneyDag.Specs

namespace LoomisWhitneyDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec :=
  fun _ _ fiber => fiber

#print axioms reduction_gate_ok
end LoomisWhitneyDag.ReductionGate
