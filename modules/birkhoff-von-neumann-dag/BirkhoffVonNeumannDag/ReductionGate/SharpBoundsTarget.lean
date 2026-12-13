import BirkhoffVonNeumannDag.Specs

open scoped Classical

namespace BirkhoffVonNeumannDag.ReductionGate


theorem reduction_gate_ok : BirkhoffVonNeumannDag.Specs.ReductionGateSpec := by
  intro _ _ decomposition
  exact decomposition

end BirkhoffVonNeumannDag.ReductionGate
