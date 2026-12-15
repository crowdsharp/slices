import DilworthErdosSzekeresDag.Specs

open scoped Classical

namespace DilworthErdosSzekeresDag.ReductionGate


theorem reduction_gate_ok : DilworthErdosSzekeresDag.Specs.ReductionGateSpec := by
  intro zero positive a b x
  by_cases h : a = 0 ∨ b = 0
  · exact zero a b x h
  · exact positive a b x (by omega) (by omega)

end DilworthErdosSzekeresDag.ReductionGate
