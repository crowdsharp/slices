import W12RockafellarProxK10Dag.Specs
import W12RockafellarProxK10Dag.PointwiseResolventSquareCompletionIdentityWitness
import W12RockafellarProxK10Dag.StrongMonotonicitySumDominanceAdapter
import W12RockafellarProxK10Dag.ResolventSquaredFactorDivisionAdapter
import W12RockafellarProxK10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    (10 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ ((1 : ℝ) / (121 : ℝ)) * (∑ i : Fin d, ((u i + gu i) - (v i + gv i)) ^ 2)

theorem target_theorem : target_conjecture :=
  W12RockafellarProxK10Dag.ReductionGate.reduction_gate_ok
    W12RockafellarProxK10Dag.PointwiseResolventSquareCompletionIdentityWitness.resolvent_sq_comp_ok
    W12RockafellarProxK10Dag.StrongMonotonicitySumDominanceAdapter.strong_mono_dom_ok
    W12RockafellarProxK10Dag.ResolventSquaredFactorDivisionAdapter.resolvent_div_ok

end SharpBounds
