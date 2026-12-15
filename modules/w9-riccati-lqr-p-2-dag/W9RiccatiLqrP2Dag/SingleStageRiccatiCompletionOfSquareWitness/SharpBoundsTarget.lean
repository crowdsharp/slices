import W9RiccatiLqrP2Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RiccatiLqrP2Dag.SingleStageRiccatiCompletionOfSquareWitness


theorem stage_riccati_sq_ok : W9RiccatiLqrP2Dag.Specs.SingleStageRiccatiCompletionOfSquareWitnessSpec := by
  intro s c
  nlinarith only [sq_nonneg ((2 : ℝ) * s + 3 * c)]

end W9RiccatiLqrP2Dag.SingleStageRiccatiCompletionOfSquareWitness
