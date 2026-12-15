import W12PlantedFiedlerM7Dag.Specs
import W12PlantedFiedlerM7Dag.IntraClusterPairwiseVarianceIdentityWitness
import W12PlantedFiedlerM7Dag.InterClusterCrossDifferenceExpansionWitness
import W12PlantedFiedlerM7Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter
import W12PlantedFiedlerM7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (u v : Fin 7 → ℝ),
    (∑ i : Fin 7, u i) + (∑ j : Fin 7, v j) = 0 →
    (∑ i : Fin 7, (u i) ^ 2) + (∑ j : Fin 7, (v j) ^ 2) ≤
      ((1 : ℝ) / (7 : ℝ)) * ((∑ i₁ : Fin 7, ∑ i₂ : Fin 7, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 7, ∑ j₂ : Fin 7, (v j₁ - v j₂) ^ 2) +
        ((1 : ℝ) / (2 : ℝ)) * (∑ i : Fin 7, ∑ j : Fin 7, (u i - v j) ^ 2))

theorem target_theorem : target_conjecture :=
  W12PlantedFiedlerM7Dag.ReductionGate.reduction_gate_ok
    W12PlantedFiedlerM7Dag.IntraClusterPairwiseVarianceIdentityWitness.intra_cluster_var_ok
    W12PlantedFiedlerM7Dag.InterClusterCrossDifferenceExpansionWitness.inter_cluster_exp_ok
    W12PlantedFiedlerM7Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter.dipole_fiedler_alg_ok

end SharpBounds
