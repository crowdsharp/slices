import SingletonPlotkinBinaryDag.Specs

namespace SingletonPlotkinBinaryDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := fun singleton plotkin => ⟨singleton, plotkin⟩

#print axioms reduction_gate_ok
end SingletonPlotkinBinaryDag.ReductionGate
