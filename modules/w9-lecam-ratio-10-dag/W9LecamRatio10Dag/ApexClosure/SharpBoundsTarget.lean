/- CrowdSharp Constructive Sub-DAG Sink Module: `W9LecamRatio10Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9LecamRatio10Dag building blocks to close summit-w9-lecam-triangular-tv-divergence-ratio-10
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9LecamRatio10Dag.Specs
import W9LecamRatio10Dag.BoundedLikelihoodAbsDiffVsSumWitness
import W9LecamRatio10Dag.PointwiseTriangularQuotientFromLinearWitness
import W9LecamRatio10Dag.FiniteAlphabetDivergenceSumAdapter
import W9LecamRatio10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ p i ≤ (10 : ℝ) * q i ∧ q i ≤ (10 : ℝ) * p i) →
    (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤ ((9 : ℝ) / (11 : ℝ)) * (∑ i : Fin n, |p i - q i|)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9LecamRatio10Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9LecamRatio10Dag.ReductionGate.reduction_gate_ok
    W9LecamRatio10Dag.BoundedLikelihoodAbsDiffVsSumWitness.likelihood_abs_vs_sum_ok
    W9LecamRatio10Dag.PointwiseTriangularQuotientFromLinearWitness.tri_quotient_bound_ok
    W9LecamRatio10Dag.FiniteAlphabetDivergenceSumAdapter.alphabet_div_sum_ok

#print axioms target_theorem

end SharpBounds
