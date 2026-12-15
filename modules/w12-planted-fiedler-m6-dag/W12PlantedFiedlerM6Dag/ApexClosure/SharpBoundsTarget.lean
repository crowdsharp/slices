import W12PlantedFiedlerM6Dag.Specs
import W12PlantedFiedlerM6Dag.IntraClusterPairwiseVarianceIdentityWitness
import W12PlantedFiedlerM6Dag.InterClusterCrossDifferenceExpansionWitness
import W12PlantedFiedlerM6Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter
import W12PlantedFiedlerM6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (u v : Fin 6 → ℝ),
    (∑ i : Fin 6, u i) + (∑ j : Fin 6, v j) = 0 →
    (∑ i : Fin 6, (u i) ^ 2) + (∑ j : Fin 6, (v j) ^ 2) ≤
      ((1 : ℝ) / (6 : ℝ)) * ((∑ i₁ : Fin 6, ∑ i₂ : Fin 6, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 6, ∑ j₂ : Fin 6, (v j₁ - v j₂) ^ 2) +
        ((1 : ℝ) / (2 : ℝ)) * (∑ i : Fin 6, ∑ j : Fin 6, (u i - v j) ^ 2))

theorem target_theorem : target_conjecture :=
  W12PlantedFiedlerM6Dag.ReductionGate.reduction_gate_ok
    W12PlantedFiedlerM6Dag.IntraClusterPairwiseVarianceIdentityWitness.intra_cluster_var_ok
    W12PlantedFiedlerM6Dag.InterClusterCrossDifferenceExpansionWitness.inter_cluster_exp_ok
    W12PlantedFiedlerM6Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter.dipole_fiedler_alg_ok

end SharpBounds
