import W12PlantedFiedlerM11Dag.Specs
import W12PlantedFiedlerM11Dag.IntraClusterPairwiseVarianceIdentityWitness
import W12PlantedFiedlerM11Dag.InterClusterCrossDifferenceExpansionWitness
import W12PlantedFiedlerM11Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter
import W12PlantedFiedlerM11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (u v : Fin 11 → ℝ),
    (∑ i : Fin 11, u i) + (∑ j : Fin 11, v j) = 0 →
    (∑ i : Fin 11, (u i) ^ 2) + (∑ j : Fin 11, (v j) ^ 2) ≤
      ((1 : ℝ) / (11 : ℝ)) * ((∑ i₁ : Fin 11, ∑ i₂ : Fin 11, (u i₁ - u i₂) ^ 2) +
        (∑ j₁ : Fin 11, ∑ j₂ : Fin 11, (v j₁ - v j₂) ^ 2) +
        ((1 : ℝ) / (2 : ℝ)) * (∑ i : Fin 11, ∑ j : Fin 11, (u i - v j) ^ 2))

theorem target_theorem : target_conjecture :=
  W12PlantedFiedlerM11Dag.ReductionGate.reduction_gate_ok
    W12PlantedFiedlerM11Dag.IntraClusterPairwiseVarianceIdentityWitness.intra_cluster_var_ok
    W12PlantedFiedlerM11Dag.InterClusterCrossDifferenceExpansionWitness.inter_cluster_exp_ok
    W12PlantedFiedlerM11Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter.dipole_fiedler_alg_ok

end SharpBounds
