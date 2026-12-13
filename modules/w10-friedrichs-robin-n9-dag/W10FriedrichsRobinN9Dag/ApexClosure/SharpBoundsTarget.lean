import W10FriedrichsRobinN9Dag.Specs
import W10FriedrichsRobinN9Dag.BoundaryDifferenceTelescopingIdentityWitness
import W10FriedrichsRobinN9Dag.SumPlusInitialCauchySchwarzWitness
import W10FriedrichsRobinN9Dag.DifferenceSequenceSubstitutionAdapter
import W10FriedrichsRobinN9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    (u 9) ^ 2 ≤ (10 : ℝ) * ((u 0) ^ 2 + (∑ j ∈ Finset.range 9, (u (j + 1) - u j) ^ 2))

example : target_conjecture = W10FriedrichsRobinN9Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10FriedrichsRobinN9Dag.ReductionGate.reduction_gate_ok
    W10FriedrichsRobinN9Dag.BoundaryDifferenceTelescopingIdentityWitness.boundary_tele_id_ok
    W10FriedrichsRobinN9Dag.SumPlusInitialCauchySchwarzWitness.sum_plus_init_cs_ok
    W10FriedrichsRobinN9Dag.DifferenceSequenceSubstitutionAdapter.diff_seq_subst_ok

end SharpBounds
