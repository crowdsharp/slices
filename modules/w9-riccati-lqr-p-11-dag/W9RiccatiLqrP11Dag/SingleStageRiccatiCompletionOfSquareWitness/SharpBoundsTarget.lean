import W9RiccatiLqrP11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RiccatiLqrP11Dag.SingleStageRiccatiCompletionOfSquareWitness


theorem stage_riccati_sq_ok : W9RiccatiLqrP11Dag.Specs.SingleStageRiccatiCompletionOfSquareWitnessSpec := by
  intro s c
  nlinarith only [sq_nonneg ((11 : ℝ) * s + 12 * c)]

end W9RiccatiLqrP11Dag.SingleStageRiccatiCompletionOfSquareWitness
