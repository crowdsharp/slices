import W11TrapezoidalPeanoN9Dag.Specs

open scoped Classical

namespace W11TrapezoidalPeanoN9Dag.ReductionGate


theorem reduction_gate_ok : W11TrapezoidalPeanoN9Dag.Specs.ReductionGateSpec := by
  intro hgreen htriangle hmass f hzero hend hdiff
  rw [hgreen f hzero hend]
  exact (htriangle f hdiff).trans_eq hmass

end W11TrapezoidalPeanoN9Dag.ReductionGate
