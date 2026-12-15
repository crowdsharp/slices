import MaxflowMincutDualityDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MaxflowMincutDualityDag.WeakFlowCutInequalityAdapter

theorem weak_flow_cut_ok : Specs.WeakFlowCutInequalityAdapterSpec := by
  intro n cap flow S h
  have hback : 0 ≤ ∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => (h u v).1
  exact (sub_le_self _ hback).trans
    (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (h u v).2)

#print axioms weak_flow_cut_ok
end MaxflowMincutDualityDag.WeakFlowCutInequalityAdapter
