/- CrowdSharp Constructive Sub-DAG Sink Module: `W9LecamRatio9Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9LecamRatio9Dag building blocks to close summit-w9-lecam-triangular-tv-divergence-ratio-9
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9LecamRatio9Dag.Specs
import W9LecamRatio9Dag.BoundedLikelihoodAbsDiffVsSumWitness
import W9LecamRatio9Dag.PointwiseTriangularQuotientFromLinearWitness
import W9LecamRatio9Dag.FiniteAlphabetDivergenceSumAdapter
import W9LecamRatio9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ p i ≤ (9 : ℝ) * q i ∧ q i ≤ (9 : ℝ) * p i) →
    (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤ ((4 : ℝ) / (5 : ℝ)) * (∑ i : Fin n, |p i - q i|)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9LecamRatio9Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9LecamRatio9Dag.ReductionGate.reduction_gate_ok
    W9LecamRatio9Dag.BoundedLikelihoodAbsDiffVsSumWitness.likelihood_abs_vs_sum_ok
    W9LecamRatio9Dag.PointwiseTriangularQuotientFromLinearWitness.tri_quotient_bound_ok
    W9LecamRatio9Dag.FiniteAlphabetDivergenceSumAdapter.alphabet_div_sum_ok

#print axioms target_theorem

end SharpBounds
