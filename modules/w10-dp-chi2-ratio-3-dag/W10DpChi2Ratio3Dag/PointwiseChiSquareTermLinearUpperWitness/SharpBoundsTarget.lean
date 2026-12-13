import W10DpChi2Ratio3Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10DpChi2Ratio3Dag.PointwiseChiSquareTermLinearUpperWitness


theorem chi2_term_linear_ok : W10DpChi2Ratio3Dag.Specs.PointwiseChiSquareTermLinearUpperWitnessSpec := by
  intro p q hq h
  apply (div_le_iff₀ hq).2
  nlinarith only [h]

end W10DpChi2Ratio3Dag.PointwiseChiSquareTermLinearUpperWitness
