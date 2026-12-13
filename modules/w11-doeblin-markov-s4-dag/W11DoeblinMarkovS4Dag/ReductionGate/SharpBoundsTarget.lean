import W11DoeblinMarkovS4Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W11DoeblinMarkovS4Dag.ReductionGate

theorem reduction_gate_ok : W11DoeblinMarkovS4Dag.Specs.ReductionGateSpec := by
  intro hshift hcolumn hmasses P u v hminor hrow hsum
  simp_rw [hshift P u v hsum]
  exact (Finset.sum_le_sum fun j _ => hcolumn P (fun i => u i - v i) hminor j).trans_eq
    (hmasses P (fun i => u i - v i) hrow)

#print axioms reduction_gate_ok

end W11DoeblinMarkovS4Dag.ReductionGate
