import W12PlantedFiedlerM8Dag.Specs
import W12PlantedFiedlerM8Dag.IntraClusterPairwiseVarianceIdentityWitness
import W12PlantedFiedlerM8Dag.InterClusterCrossDifferenceExpansionWitness
import W12PlantedFiedlerM8Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter
import W12PlantedFiedlerM8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (u v : Fin 8 → ℝ),
    (∑ i : Fin 8, u i) + (∑ j : Fin 8, v j) = 0 →
    (∑ i : Fin 8, (u i) ^ 2) + (∑ j : Fin 8, (v j) ^ 2) ≤
      ((1 : ℝ) / (8 : ℝ)) * ((∑ i₁ : Fin 8, ∑ i₂ : Fin 8, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 8, ∑ j₂ : Fin 8, (v j₁ - v j₂) ^ 2) +
        ((1 : ℝ) / (2 : ℝ)) * (∑ i : Fin 8, ∑ j : Fin 8, (u i - v j) ^ 2))

theorem target_theorem : target_conjecture :=
  W12PlantedFiedlerM8Dag.ReductionGate.reduction_gate_ok
    W12PlantedFiedlerM8Dag.IntraClusterPairwiseVarianceIdentityWitness.intra_cluster_var_ok
    W12PlantedFiedlerM8Dag.InterClusterCrossDifferenceExpansionWitness.inter_cluster_exp_ok
    W12PlantedFiedlerM8Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter.dipole_fiedler_alg_ok

end SharpBounds
