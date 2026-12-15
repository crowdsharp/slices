import W12RockafellarProxK10Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12RockafellarProxK10Dag.StrongMonotonicitySumDominanceAdapter


theorem strong_mono_dom_ok : W12RockafellarProxK10Dag.Specs.StrongMonotonicitySumDominanceAdapterSpec := by
  intro d u v gu gv hsq hmono
  have hres : 0 ≤ ∑ i : Fin d, ((gu i - gv i) - (10 : ℝ) * (u i - v i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  linarith only [hmono, hres]

end W12RockafellarProxK10Dag.StrongMonotonicitySumDominanceAdapter
