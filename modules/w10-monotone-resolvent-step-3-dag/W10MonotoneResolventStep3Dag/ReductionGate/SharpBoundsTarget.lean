import W10MonotoneResolventStep3Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10MonotoneResolventStep3Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro identity residual scaling n a b h
  apply scaling
  linarith only [h, identity n a b, residual n a b]

#print axioms reduction_gate_ok
end W10MonotoneResolventStep3Dag.ReductionGate
