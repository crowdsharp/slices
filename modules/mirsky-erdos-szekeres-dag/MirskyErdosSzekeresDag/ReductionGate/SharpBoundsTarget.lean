import MirskyErdosSzekeresDag.Specs

namespace MirskyErdosSzekeresDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := fun mirsky erdos => ⟨mirsky, erdos⟩

#print axioms reduction_gate_ok
end MirskyErdosSzekeresDag.ReductionGate
