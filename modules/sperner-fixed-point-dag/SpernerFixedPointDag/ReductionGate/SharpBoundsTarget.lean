import SpernerFixedPointDag.Specs

namespace SpernerFixedPointDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := fun parity bracket => ⟨parity, bracket⟩

#print axioms reduction_gate_ok
end SpernerFixedPointDag.ReductionGate
