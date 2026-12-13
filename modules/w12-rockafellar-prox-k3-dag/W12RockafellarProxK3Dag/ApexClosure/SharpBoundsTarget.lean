import W12RockafellarProxK3Dag.Specs
import W12RockafellarProxK3Dag.PointwiseResolventSquareCompletionIdentityWitness
import W12RockafellarProxK3Dag.StrongMonotonicitySumDominanceAdapter
import W12RockafellarProxK3Dag.ResolventSquaredFactorDivisionAdapter
import W12RockafellarProxK3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    (3 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ ((1 : ℝ) / (16 : ℝ)) * (∑ i : Fin d, ((u i + gu i) - (v i + gv i)) ^ 2)

theorem target_theorem : target_conjecture :=
  W12RockafellarProxK3Dag.ReductionGate.reduction_gate_ok
    W12RockafellarProxK3Dag.PointwiseResolventSquareCompletionIdentityWitness.resolvent_sq_comp_ok
    W12RockafellarProxK3Dag.StrongMonotonicitySumDominanceAdapter.strong_mono_dom_ok
    W12RockafellarProxK3Dag.ResolventSquaredFactorDivisionAdapter.resolvent_div_ok

end SharpBounds
