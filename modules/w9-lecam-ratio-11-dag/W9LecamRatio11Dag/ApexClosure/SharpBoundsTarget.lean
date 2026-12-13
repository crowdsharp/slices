/- CrowdSharp Constructive Sub-DAG Sink Module: `W9LecamRatio11Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W9LecamRatio11Dag building blocks to close summit-w9-lecam-triangular-tv-divergence-ratio-11
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W9LecamRatio11Dag.Specs
import W9LecamRatio11Dag.BoundedLikelihoodAbsDiffVsSumWitness
import W9LecamRatio11Dag.PointwiseTriangularQuotientFromLinearWitness
import W9LecamRatio11Dag.FiniteAlphabetDivergenceSumAdapter
import W9LecamRatio11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ p i ≤ (11 : ℝ) * q i ∧ q i ≤ (11 : ℝ) * p i) →
    (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤ ((5 : ℝ) / (6 : ℝ)) * (∑ i : Fin n, |p i - q i|)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W9LecamRatio11Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W9LecamRatio11Dag.ReductionGate.reduction_gate_ok
    W9LecamRatio11Dag.BoundedLikelihoodAbsDiffVsSumWitness.likelihood_abs_vs_sum_ok
    W9LecamRatio11Dag.PointwiseTriangularQuotientFromLinearWitness.tri_quotient_bound_ok
    W9LecamRatio11Dag.FiniteAlphabetDivergenceSumAdapter.alphabet_div_sum_ok

#print axioms target_theorem

end SharpBounds
