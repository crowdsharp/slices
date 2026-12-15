/- CrowdSharp Constructive Sub-DAG Sink Module: `W10FriedrichsRobinN3Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10FriedrichsRobinN3Dag building blocks to close summit-w10-friedrichs-robin-boundary-poincare-n3
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10FriedrichsRobinN3Dag.Specs
import W10FriedrichsRobinN3Dag.BoundaryDifferenceTelescopingIdentityWitness
import W10FriedrichsRobinN3Dag.SumPlusInitialCauchySchwarzWitness
import W10FriedrichsRobinN3Dag.DifferenceSequenceSubstitutionAdapter
import W10FriedrichsRobinN3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    (u 3) ^ 2 ≤ (4 : ℝ) * ((u 0) ^ 2 + (∑ j ∈ Finset.range 3, (u (j + 1) - u j) ^ 2))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W10FriedrichsRobinN3Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W10FriedrichsRobinN3Dag.ReductionGate.reduction_gate_ok
    W10FriedrichsRobinN3Dag.BoundaryDifferenceTelescopingIdentityWitness.boundary_tele_id_ok
    W10FriedrichsRobinN3Dag.SumPlusInitialCauchySchwarzWitness.sum_plus_init_cs_ok
    W10FriedrichsRobinN3Dag.DifferenceSequenceSubstitutionAdapter.diff_seq_subst_ok

#print axioms target_theorem

end SharpBounds
