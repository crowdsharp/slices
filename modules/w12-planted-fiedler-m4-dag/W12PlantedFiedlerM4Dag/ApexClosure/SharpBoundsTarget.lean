import W12PlantedFiedlerM4Dag.Specs
import W12PlantedFiedlerM4Dag.IntraClusterPairwiseVarianceIdentityWitness
import W12PlantedFiedlerM4Dag.InterClusterCrossDifferenceExpansionWitness
import W12PlantedFiedlerM4Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter
import W12PlantedFiedlerM4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (u v : Fin 4 → ℝ),
    (∑ i : Fin 4, u i) + (∑ j : Fin 4, v j) = 0 →
    (∑ i : Fin 4, (u i) ^ 2) + (∑ j : Fin 4, (v j) ^ 2) ≤
      ((1 : ℝ) / (4 : ℝ)) * ((∑ i₁ : Fin 4, ∑ i₂ : Fin 4, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 4, ∑ j₂ : Fin 4, (v j₁ - v j₂) ^ 2) +
        ((1 : ℝ) / (2 : ℝ)) * (∑ i : Fin 4, ∑ j : Fin 4, (u i - v j) ^ 2))

theorem target_theorem : target_conjecture :=
  W12PlantedFiedlerM4Dag.ReductionGate.reduction_gate_ok
    W12PlantedFiedlerM4Dag.IntraClusterPairwiseVarianceIdentityWitness.intra_cluster_var_ok
    W12PlantedFiedlerM4Dag.InterClusterCrossDifferenceExpansionWitness.inter_cluster_exp_ok
    W12PlantedFiedlerM4Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter.dipole_fiedler_alg_ok

end SharpBounds
