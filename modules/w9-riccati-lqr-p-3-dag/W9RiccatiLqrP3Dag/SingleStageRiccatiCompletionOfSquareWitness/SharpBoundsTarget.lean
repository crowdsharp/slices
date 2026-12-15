import W9RiccatiLqrP3Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RiccatiLqrP3Dag.SingleStageRiccatiCompletionOfSquareWitness


theorem stage_riccati_sq_ok : W9RiccatiLqrP3Dag.Specs.SingleStageRiccatiCompletionOfSquareWitnessSpec := by
  intro s c
  nlinarith only [sq_nonneg ((3 : ℝ) * s + 4 * c)]

end W9RiccatiLqrP3Dag.SingleStageRiccatiCompletionOfSquareWitness
