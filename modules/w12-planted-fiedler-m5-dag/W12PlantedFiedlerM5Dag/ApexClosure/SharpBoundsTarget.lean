import W12PlantedFiedlerM5Dag.Specs
import W12PlantedFiedlerM5Dag.IntraClusterPairwiseVarianceIdentityWitness
import W12PlantedFiedlerM5Dag.InterClusterCrossDifferenceExpansionWitness
import W12PlantedFiedlerM5Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter
import W12PlantedFiedlerM5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (u v : Fin 5 → ℝ),
    (∑ i : Fin 5, u i) + (∑ j : Fin 5, v j) = 0 →
    (∑ i : Fin 5, (u i) ^ 2) + (∑ j : Fin 5, (v j) ^ 2) ≤
      ((1 : ℝ) / (5 : ℝ)) * ((∑ i₁ : Fin 5, ∑ i₂ : Fin 5, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 5, ∑ j₂ : Fin 5, (v j₁ - v j₂) ^ 2) +
        ((1 : ℝ) / (2 : ℝ)) * (∑ i : Fin 5, ∑ j : Fin 5, (u i - v j) ^ 2))

theorem target_theorem : target_conjecture :=
  W12PlantedFiedlerM5Dag.ReductionGate.reduction_gate_ok
    W12PlantedFiedlerM5Dag.IntraClusterPairwiseVarianceIdentityWitness.intra_cluster_var_ok
    W12PlantedFiedlerM5Dag.InterClusterCrossDifferenceExpansionWitness.inter_cluster_exp_ok
    W12PlantedFiedlerM5Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter.dipole_fiedler_alg_ok

end SharpBounds
