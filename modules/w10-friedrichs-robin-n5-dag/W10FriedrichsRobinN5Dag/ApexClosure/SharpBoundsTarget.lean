import W10FriedrichsRobinN5Dag.Specs
import W10FriedrichsRobinN5Dag.BoundaryDifferenceTelescopingIdentityWitness
import W10FriedrichsRobinN5Dag.SumPlusInitialCauchySchwarzWitness
import W10FriedrichsRobinN5Dag.DifferenceSequenceSubstitutionAdapter
import W10FriedrichsRobinN5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    (u 5) ^ 2 ≤ (6 : ℝ) * ((u 0) ^ 2 + (∑ j ∈ Finset.range 5, (u (j + 1) - u j) ^ 2))

example : target_conjecture = W10FriedrichsRobinN5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10FriedrichsRobinN5Dag.ReductionGate.reduction_gate_ok
    W10FriedrichsRobinN5Dag.BoundaryDifferenceTelescopingIdentityWitness.boundary_tele_id_ok
    W10FriedrichsRobinN5Dag.SumPlusInitialCauchySchwarzWitness.sum_plus_init_cs_ok
    W10FriedrichsRobinN5Dag.DifferenceSequenceSubstitutionAdapter.diff_seq_subst_ok

end SharpBounds
