import W10DpChi2Ratio8Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10DpChi2Ratio8Dag.PointwiseChiSquareTermLinearUpperWitness

theorem chi2_term_linear_ok : Specs.PointwiseChiSquareTermLinearUpperWitnessSpec := by
  intro p q hq h
  apply (div_le_iff₀ hq).mpr
  nlinarith only [h]

#print axioms chi2_term_linear_ok
end W10DpChi2Ratio8Dag.PointwiseChiSquareTermLinearUpperWitness
