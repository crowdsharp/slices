import W9RiccatiLqrP9Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RiccatiLqrP9Dag.SingleStageRiccatiCompletionOfSquareWitness


theorem stage_riccati_sq_ok : W9RiccatiLqrP9Dag.Specs.SingleStageRiccatiCompletionOfSquareWitnessSpec := by
  intro s c
  nlinarith only [sq_nonneg ((9 : ℝ) * s + 10 * c)]

end W9RiccatiLqrP9Dag.SingleStageRiccatiCompletionOfSquareWitness
