import W9RiccatiLqrP7Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9RiccatiLqrP7Dag.SingleStageRiccatiCompletionOfSquareWitness

theorem stage_riccati_sq_ok : Specs.SingleStageRiccatiCompletionOfSquareWitnessSpec := by
  intro s c
  nlinarith only [sq_nonneg ((7 : ℝ) * s + 8 * c)]

#print axioms stage_riccati_sq_ok
end W9RiccatiLqrP7Dag.SingleStageRiccatiCompletionOfSquareWitness
