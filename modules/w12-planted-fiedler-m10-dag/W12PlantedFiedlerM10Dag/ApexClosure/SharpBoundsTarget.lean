import W12PlantedFiedlerM10Dag.Specs
import W12PlantedFiedlerM10Dag.IntraClusterPairwiseVarianceIdentityWitness
import W12PlantedFiedlerM10Dag.InterClusterCrossDifferenceExpansionWitness
import W12PlantedFiedlerM10Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter
import W12PlantedFiedlerM10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (u v : Fin 10 → ℝ),
    (∑ i : Fin 10, u i) + (∑ j : Fin 10, v j) = 0 →
    (∑ i : Fin 10, (u i) ^ 2) + (∑ j : Fin 10, (v j) ^ 2) ≤
      ((1 : ℝ) / (10 : ℝ)) * ((∑ i₁ : Fin 10, ∑ i₂ : Fin 10, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 10, ∑ j₂ : Fin 10, (v j₁ - v j₂) ^ 2) +
        ((1 : ℝ) / (2 : ℝ)) * (∑ i : Fin 10, ∑ j : Fin 10, (u i - v j) ^ 2))

theorem target_theorem : target_conjecture :=
  W12PlantedFiedlerM10Dag.ReductionGate.reduction_gate_ok
    W12PlantedFiedlerM10Dag.IntraClusterPairwiseVarianceIdentityWitness.intra_cluster_var_ok
    W12PlantedFiedlerM10Dag.InterClusterCrossDifferenceExpansionWitness.inter_cluster_exp_ok
    W12PlantedFiedlerM10Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter.dipole_fiedler_alg_ok

end SharpBounds
