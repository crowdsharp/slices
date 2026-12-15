import W12FrankWolfeGapL10Dag.Specs

namespace W12FrankWolfeGapL10Dag.ReductionGate

theorem reduction_gate_ok : W12FrankWolfeGapL10Dag.Specs.ReductionGateSpec := by
  intro hbase _ htel K h _ hzero hstep
  let A (j : ℕ) : ℝ := (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j
  apply htel K A (hbase (h 0) hzero)
  intro j hj
  simpa only [A, Nat.add_assoc] using hstep j hj

#print axioms reduction_gate_ok

end W12FrankWolfeGapL10Dag.ReductionGate
