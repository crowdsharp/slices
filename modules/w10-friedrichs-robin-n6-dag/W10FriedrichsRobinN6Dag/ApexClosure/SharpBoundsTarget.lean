/- CrowdSharp Constructive Sub-DAG Sink Module: `W10FriedrichsRobinN6Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10FriedrichsRobinN6Dag building blocks to close summit-w10-friedrichs-robin-boundary-poincare-n6
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10FriedrichsRobinN6Dag.Specs
import W10FriedrichsRobinN6Dag.BoundaryDifferenceTelescopingIdentityWitness
import W10FriedrichsRobinN6Dag.SumPlusInitialCauchySchwarzWitness
import W10FriedrichsRobinN6Dag.DifferenceSequenceSubstitutionAdapter
import W10FriedrichsRobinN6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    (u 6) ^ 2 ≤ (7 : ℝ) * ((u 0) ^ 2 + (∑ j ∈ Finset.range 6, (u (j + 1) - u j) ^ 2))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W10FriedrichsRobinN6Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W10FriedrichsRobinN6Dag.ReductionGate.reduction_gate_ok
    W10FriedrichsRobinN6Dag.BoundaryDifferenceTelescopingIdentityWitness.boundary_tele_id_ok
    W10FriedrichsRobinN6Dag.SumPlusInitialCauchySchwarzWitness.sum_plus_init_cs_ok
    W10FriedrichsRobinN6Dag.DifferenceSequenceSubstitutionAdapter.diff_seq_subst_ok

#print axioms target_theorem

end SharpBounds
