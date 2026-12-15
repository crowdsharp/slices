import W12PlantedFiedlerM2Dag.Specs
import W12PlantedFiedlerM2Dag.IntraClusterPairwiseVarianceIdentityWitness
import W12PlantedFiedlerM2Dag.InterClusterCrossDifferenceExpansionWitness
import W12PlantedFiedlerM2Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter
import W12PlantedFiedlerM2Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (u v : Fin 2 → ℝ),
    (∑ i : Fin 2, u i) + (∑ j : Fin 2, v j) = 0 →
    (∑ i : Fin 2, (u i) ^ 2) + (∑ j : Fin 2, (v j) ^ 2) ≤
      ((1 : ℝ) / (2 : ℝ)) * ((∑ i₁ : Fin 2, ∑ i₂ : Fin 2, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 2, ∑ j₂ : Fin 2, (v j₁ - v j₂) ^ 2) +
        ((1 : ℝ) / (2 : ℝ)) * (∑ i : Fin 2, ∑ j : Fin 2, (u i - v j) ^ 2))

theorem target_theorem : target_conjecture :=
  W12PlantedFiedlerM2Dag.ReductionGate.reduction_gate_ok
    W12PlantedFiedlerM2Dag.IntraClusterPairwiseVarianceIdentityWitness.intra_cluster_var_ok
    W12PlantedFiedlerM2Dag.InterClusterCrossDifferenceExpansionWitness.inter_cluster_exp_ok
    W12PlantedFiedlerM2Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter.dipole_fiedler_alg_ok

end SharpBounds
