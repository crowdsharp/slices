import PlotkinSingletonConversesDag.Specs

namespace PlotkinSingletonConversesDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := fun plotkin singleton => ⟨plotkin, singleton⟩

#print axioms reduction_gate_ok
end PlotkinSingletonConversesDag.ReductionGate
