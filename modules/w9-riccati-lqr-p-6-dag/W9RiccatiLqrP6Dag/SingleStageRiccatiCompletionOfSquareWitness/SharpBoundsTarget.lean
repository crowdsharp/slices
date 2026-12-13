import W9RiccatiLqrP6Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9RiccatiLqrP6Dag.SingleStageRiccatiCompletionOfSquareWitness

theorem stage_riccati_sq_ok : Specs.SingleStageRiccatiCompletionOfSquareWitnessSpec := by
  intro s c
  nlinarith only [sq_nonneg ((6 : ℝ) * s + 7 * c)]

#print axioms stage_riccati_sq_ok
end W9RiccatiLqrP6Dag.SingleStageRiccatiCompletionOfSquareWitness
