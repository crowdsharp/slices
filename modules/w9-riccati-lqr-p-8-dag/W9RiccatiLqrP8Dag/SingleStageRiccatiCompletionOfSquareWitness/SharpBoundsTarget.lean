import W9RiccatiLqrP8Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RiccatiLqrP8Dag.SingleStageRiccatiCompletionOfSquareWitness


theorem stage_riccati_sq_ok : W9RiccatiLqrP8Dag.Specs.SingleStageRiccatiCompletionOfSquareWitnessSpec := by
  intro s c
  nlinarith only [sq_nonneg ((8 : ℝ) * s + 9 * c)]

end W9RiccatiLqrP8Dag.SingleStageRiccatiCompletionOfSquareWitness
