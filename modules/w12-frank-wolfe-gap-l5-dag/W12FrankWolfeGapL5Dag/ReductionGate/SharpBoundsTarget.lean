import W12FrankWolfeGapL5Dag.Specs

open scoped Classical

namespace W12FrankWolfeGapL5Dag.ReductionGate


theorem reduction_gate_ok : W12FrankWolfeGapL5Dag.Specs.ReductionGateSpec := by
  intro hbase _ htel K h _ h₀ hstep
  let A (j : ℕ) : ℝ := (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) * h j
  exact htel K A (hbase (h 0) h₀) hstep

end W12FrankWolfeGapL5Dag.ReductionGate
