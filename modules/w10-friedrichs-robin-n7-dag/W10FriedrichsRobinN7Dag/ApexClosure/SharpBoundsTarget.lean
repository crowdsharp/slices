/- CrowdSharp Constructive Sub-DAG Sink Module: `W10FriedrichsRobinN7Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10FriedrichsRobinN7Dag building blocks to close summit-w10-friedrichs-robin-boundary-poincare-n7
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10FriedrichsRobinN7Dag.Specs
import W10FriedrichsRobinN7Dag.BoundaryDifferenceTelescopingIdentityWitness
import W10FriedrichsRobinN7Dag.SumPlusInitialCauchySchwarzWitness
import W10FriedrichsRobinN7Dag.DifferenceSequenceSubstitutionAdapter
import W10FriedrichsRobinN7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    (u 7) ^ 2 ≤ (8 : ℝ) * ((u 0) ^ 2 + (∑ j ∈ Finset.range 7, (u (j + 1) - u j) ^ 2))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W10FriedrichsRobinN7Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W10FriedrichsRobinN7Dag.ReductionGate.reduction_gate_ok
    W10FriedrichsRobinN7Dag.BoundaryDifferenceTelescopingIdentityWitness.boundary_tele_id_ok
    W10FriedrichsRobinN7Dag.SumPlusInitialCauchySchwarzWitness.sum_plus_init_cs_ok
    W10FriedrichsRobinN7Dag.DifferenceSequenceSubstitutionAdapter.diff_seq_subst_ok

#print axioms target_theorem

end SharpBounds
