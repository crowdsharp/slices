/- CrowdSharp Constructive Sub-DAG Sink Module: `PinskerKlTvDag.ApexClosure`
   Role: Top-level .olean assembly sink importing PinskerKlTvDag building blocks to close summit-pinsker-bretagnolle-huber
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import PinskerKlTvDag.Specs
import PinskerKlTvDag.ScheffePositiveExcessTvIdentityAdapter
import PinskerKlTvDag.BinaryScalarPinskerInequalityWitness
import PinskerKlTvDag.PartitionLogSumKlCoarseningWitness
import PinskerKlTvDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (P Q : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ P i ∧ 0 < Q i) →
    (∑ i : Fin n, P i = 1) →
    (∑ i : Fin n, Q i = 1) →
    (((1 / 2 : ℝ) * ∑ i : Fin n, |P i - Q i|) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, P i * Real.log (P i / Q i)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `PinskerKlTvDag.*` modules:
theorem target_theorem : target_conjecture :=
  PinskerKlTvDag.ReductionGate.reduction_gate_ok
    PinskerKlTvDag.ScheffePositiveExcessTvIdentityAdapter.scheffe_tv_identity_ok
    PinskerKlTvDag.BinaryScalarPinskerInequalityWitness.binary_scalar_pinsker_ok
    PinskerKlTvDag.PartitionLogSumKlCoarseningWitness.partition_log_sum_kl_ok

#print axioms target_theorem

end SharpBounds
