import W12WardropPoaBeta10Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12WardropPoaBeta10Dag.WardropNetworkCostAggregationAdapter


theorem wardrop_net_agg_ok : W12WardropPoaBeta10Dag.Specs.WardropNetworkCostAggregationAdapterSpec := by
  intro n a b x y hpoint hvar
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hpoint e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  linarith only [hs, hvar]

end W12WardropPoaBeta10Dag.WardropNetworkCostAggregationAdapter
