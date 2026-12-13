import W12RockafellarProxK5Dag.Specs
import W12RockafellarProxK5Dag.PointwiseResolventSquareCompletionIdentityWitness
import W12RockafellarProxK5Dag.StrongMonotonicitySumDominanceAdapter
import W12RockafellarProxK5Dag.ResolventSquaredFactorDivisionAdapter
import W12RockafellarProxK5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    (5 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ ((1 : ℝ) / (36 : ℝ)) * (∑ i : Fin d, ((u i + gu i) - (v i + gv i)) ^ 2)

theorem target_theorem : target_conjecture :=
  W12RockafellarProxK5Dag.ReductionGate.reduction_gate_ok
    W12RockafellarProxK5Dag.PointwiseResolventSquareCompletionIdentityWitness.resolvent_sq_comp_ok
    W12RockafellarProxK5Dag.StrongMonotonicitySumDominanceAdapter.strong_mono_dom_ok
    W12RockafellarProxK5Dag.ResolventSquaredFactorDivisionAdapter.resolvent_div_ok

end SharpBounds
