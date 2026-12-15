/- CrowdSharp Constructive Sub-DAG Sink Module: `W10FriedrichsRobinN2Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10FriedrichsRobinN2Dag building blocks to close summit-w10-friedrichs-robin-boundary-poincare-n2
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10FriedrichsRobinN2Dag.Specs
import W10FriedrichsRobinN2Dag.BoundaryDifferenceTelescopingIdentityWitness
import W10FriedrichsRobinN2Dag.SumPlusInitialCauchySchwarzWitness
import W10FriedrichsRobinN2Dag.DifferenceSequenceSubstitutionAdapter
import W10FriedrichsRobinN2Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    (u 2) ^ 2 ≤ (3 : ℝ) * ((u 0) ^ 2 + (∑ j ∈ Finset.range 2, (u (j + 1) - u j) ^ 2))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W10FriedrichsRobinN2Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W10FriedrichsRobinN2Dag.ReductionGate.reduction_gate_ok
    W10FriedrichsRobinN2Dag.BoundaryDifferenceTelescopingIdentityWitness.boundary_tele_id_ok
    W10FriedrichsRobinN2Dag.SumPlusInitialCauchySchwarzWitness.sum_plus_init_cs_ok
    W10FriedrichsRobinN2Dag.DifferenceSequenceSubstitutionAdapter.diff_seq_subst_ok

#print axioms target_theorem

end SharpBounds
