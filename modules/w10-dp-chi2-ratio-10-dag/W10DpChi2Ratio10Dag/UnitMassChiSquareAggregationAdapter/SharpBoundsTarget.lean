import W10DpChi2Ratio10Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W10DpChi2Ratio10Dag.UnitMassChiSquareAggregationAdapter

theorem unit_mass_chi2_agg_ok : Specs.UnitMassChiSquareAggregationAdapterSpec := by
  intro n p q h hp
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rwa [← Finset.mul_sum, hp, mul_one] at hs

#print axioms unit_mass_chi2_agg_ok
end W10DpChi2Ratio10Dag.UnitMassChiSquareAggregationAdapter
