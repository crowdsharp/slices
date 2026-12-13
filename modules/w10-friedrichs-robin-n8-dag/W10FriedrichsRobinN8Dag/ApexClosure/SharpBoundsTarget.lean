import W10FriedrichsRobinN8Dag.Specs
import W10FriedrichsRobinN8Dag.BoundaryDifferenceTelescopingIdentityWitness
import W10FriedrichsRobinN8Dag.SumPlusInitialCauchySchwarzWitness
import W10FriedrichsRobinN8Dag.DifferenceSequenceSubstitutionAdapter
import W10FriedrichsRobinN8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ u : ℕ → ℝ,
    (u 8) ^ 2 ≤ (9 : ℝ) * ((u 0) ^ 2 + (∑ j ∈ Finset.range 8, (u (j + 1) - u j) ^ 2))

example : target_conjecture = W10FriedrichsRobinN8Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10FriedrichsRobinN8Dag.ReductionGate.reduction_gate_ok
    W10FriedrichsRobinN8Dag.BoundaryDifferenceTelescopingIdentityWitness.boundary_tele_id_ok
    W10FriedrichsRobinN8Dag.SumPlusInitialCauchySchwarzWitness.sum_plus_init_cs_ok
    W10FriedrichsRobinN8Dag.DifferenceSequenceSubstitutionAdapter.diff_seq_subst_ok

end SharpBounds
