import SauerShelahVcDag.Specs

open scoped Classical

namespace SauerShelahVcDag.ReductionGate


theorem reduction_gate_ok : SauerShelahVcDag.Specs.ReductionGateSpec := by
  intro _ _ inductionWitness
  exact inductionWitness

end SauerShelahVcDag.ReductionGate
