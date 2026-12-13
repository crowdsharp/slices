import W10FriedrichsRobinN4Dag.Specs
import W10FriedrichsRobinN4Dag.BoundaryDifferenceTelescopingIdentityWitness
import W10FriedrichsRobinN4Dag.SumPlusInitialCauchySchwarzWitness
import W10FriedrichsRobinN4Dag.DifferenceSequenceSubstitutionAdapter
import W10FriedrichsRobinN4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    (u 4) ^ 2 ≤ (5 : ℝ) * ((u 0) ^ 2 + (∑ j ∈ Finset.range 4, (u (j + 1) - u j) ^ 2))

example : target_conjecture = W10FriedrichsRobinN4Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10FriedrichsRobinN4Dag.ReductionGate.reduction_gate_ok
    W10FriedrichsRobinN4Dag.BoundaryDifferenceTelescopingIdentityWitness.boundary_tele_id_ok
    W10FriedrichsRobinN4Dag.SumPlusInitialCauchySchwarzWitness.sum_plus_init_cs_ok
    W10FriedrichsRobinN4Dag.DifferenceSequenceSubstitutionAdapter.diff_seq_subst_ok

end SharpBounds
