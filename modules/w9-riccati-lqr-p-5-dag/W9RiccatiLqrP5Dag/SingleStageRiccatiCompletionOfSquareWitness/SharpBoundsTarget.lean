import W9RiccatiLqrP5Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9RiccatiLqrP5Dag.SingleStageRiccatiCompletionOfSquareWitness

theorem stage_riccati_sq_ok : Specs.SingleStageRiccatiCompletionOfSquareWitnessSpec := by
  intro s c
  nlinarith only [sq_nonneg ((5 : ℝ) * s + 6 * c)]

#print axioms stage_riccati_sq_ok
end W9RiccatiLqrP5Dag.SingleStageRiccatiCompletionOfSquareWitness
