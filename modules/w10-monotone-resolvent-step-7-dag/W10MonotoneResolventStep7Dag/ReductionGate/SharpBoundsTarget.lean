import W10MonotoneResolventStep7Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10MonotoneResolventStep7Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro identity residual scaling n a b h
  apply scaling
  linarith only [h, identity n a b, residual n a b]

#print axioms reduction_gate_ok
end W10MonotoneResolventStep7Dag.ReductionGate
