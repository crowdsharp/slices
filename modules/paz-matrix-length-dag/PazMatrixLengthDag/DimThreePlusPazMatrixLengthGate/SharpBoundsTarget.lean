import PazMatrixLengthDag.Specs

open scoped Classical

namespace PazMatrixLengthDag.DimThreePlusPazMatrixLengthGate


theorem paz_n3_plus_gate_ok : PazMatrixLengthDag.Specs.DimThreePlusPazMatrixLengthGateSpec := by
  intro htwo hlarge n m A hn hspan
  by_cases heq : n = 2
  · exact htwo n m A heq hspan
  · exact hlarge n m A (by omega) hspan

end PazMatrixLengthDag.DimThreePlusPazMatrixLengthGate
