import CayleyHamilton2x2Dag.Specs
import Mathlib.Tactic.FinCases
namespace CayleyHamilton2x2Dag.ReductionGate
open CayleyHamilton2x2Dag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro _ diag off R _ A
  have hd := diag A
  have ho := off A
  ext i j
  fin_cases i <;> fin_cases j
  · exact hd.1
  · exact ho.1
  · exact ho.2
  · exact hd.2
#print axioms reduction_gate_ok
end CayleyHamilton2x2Dag.ReductionGate
