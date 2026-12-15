import W9RiccatiLqrP10Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RiccatiLqrP10Dag.SingleStageRiccatiCompletionOfSquareWitness


theorem stage_riccati_sq_ok : W9RiccatiLqrP10Dag.Specs.SingleStageRiccatiCompletionOfSquareWitnessSpec := by
  intro s c
  nlinarith only [sq_nonneg ((10 : ℝ) * s + 11 * c)]

end W9RiccatiLqrP10Dag.SingleStageRiccatiCompletionOfSquareWitness
