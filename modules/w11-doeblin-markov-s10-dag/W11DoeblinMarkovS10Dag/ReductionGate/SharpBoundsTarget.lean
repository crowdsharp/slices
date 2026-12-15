import W11DoeblinMarkovS10Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W11DoeblinMarkovS10Dag.ReductionGate


theorem reduction_gate_ok : W11DoeblinMarkovS10Dag.Specs.ReductionGateSpec := by
  intro hshift htriangle hmass P u v hfloor hrow hmean
  have hcol := htriangle P (fun i => u i - v i) hfloor
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcol j)
  simp_rw [← hshift P u v hmean] at hs
  exact hs.trans_eq (hmass P (fun i => u i - v i) hrow)

end W11DoeblinMarkovS10Dag.ReductionGate
