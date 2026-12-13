import W10DpChi2Ratio11Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace W10DpChi2Ratio11Dag.UnitMassChiSquareAggregationAdapter


theorem unit_mass_chi2_agg_ok : W10DpChi2Ratio11Dag.Specs.UnitMassChiSquareAggregationAdapterSpec := by
  intro n p q h hmass
  simpa only [← Finset.mul_sum, hmass, mul_one] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)

end W10DpChi2Ratio11Dag.UnitMassChiSquareAggregationAdapter
