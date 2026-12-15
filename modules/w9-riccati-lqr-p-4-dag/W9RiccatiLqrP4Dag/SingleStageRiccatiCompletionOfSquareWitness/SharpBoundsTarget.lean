import W9RiccatiLqrP4Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RiccatiLqrP4Dag.SingleStageRiccatiCompletionOfSquareWitness


theorem stage_riccati_sq_ok : W9RiccatiLqrP4Dag.Specs.SingleStageRiccatiCompletionOfSquareWitnessSpec := by
  intro s c
  nlinarith only [sq_nonneg ((4 : ℝ) * s + 5 * c)]

end W9RiccatiLqrP4Dag.SingleStageRiccatiCompletionOfSquareWitness
