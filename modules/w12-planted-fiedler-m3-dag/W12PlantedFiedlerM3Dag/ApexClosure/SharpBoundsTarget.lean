import W12PlantedFiedlerM3Dag.Specs
import W12PlantedFiedlerM3Dag.IntraClusterPairwiseVarianceIdentityWitness
import W12PlantedFiedlerM3Dag.InterClusterCrossDifferenceExpansionWitness
import W12PlantedFiedlerM3Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter
import W12PlantedFiedlerM3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (u v : Fin 3 → ℝ),
    (∑ i : Fin 3, u i) + (∑ j : Fin 3, v j) = 0 →
    (∑ i : Fin 3, (u i) ^ 2) + (∑ j : Fin 3, (v j) ^ 2) ≤
      ((1 : ℝ) / (3 : ℝ)) * ((∑ i₁ : Fin 3, ∑ i₂ : Fin 3, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 3, ∑ j₂ : Fin 3, (v j₁ - v j₂) ^ 2) +
        ((1 : ℝ) / (2 : ℝ)) * (∑ i : Fin 3, ∑ j : Fin 3, (u i - v j) ^ 2))

theorem target_theorem : target_conjecture :=
  W12PlantedFiedlerM3Dag.ReductionGate.reduction_gate_ok
    W12PlantedFiedlerM3Dag.IntraClusterPairwiseVarianceIdentityWitness.intra_cluster_var_ok
    W12PlantedFiedlerM3Dag.InterClusterCrossDifferenceExpansionWitness.inter_cluster_exp_ok
    W12PlantedFiedlerM3Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter.dipole_fiedler_alg_ok

end SharpBounds
