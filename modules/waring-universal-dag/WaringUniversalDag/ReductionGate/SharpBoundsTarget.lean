import WaringUniversalDag.Specs
namespace WaringUniversalDag.ReductionGate
open WaringUniversalDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := fun cubes identity fourth n =>
  ⟨cubes n, fourth identity n⟩
#print axioms reduction_gate_ok
end WaringUniversalDag.ReductionGate
