import GaleShapleyMatchingDag.Specs
import GaleShapleyMatchingDag.SmallOrderUpToOneStableEliminator
import GaleShapleyMatchingDag.FiniteMatchingInjectiveBijectiveAdapter
import GaleShapleyMatchingDag.DeferredAcceptanceMultiAgentWitness
import GaleShapleyMatchingDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (prefP prefR : Fin n → Fin n → ℕ),
    (∀ u : Fin n, Function.Injective (prefP u)) →
    (∀ v : Fin n, Function.Injective (prefR v)) →
    ∃ μ : Fin n → Fin n,
      Function.Bijective μ ∧
      ¬ ∃ (u v u' : Fin n), μ u' = v ∧ prefP u v < prefP u (μ u) ∧ prefR v u < prefR v u'

example : target_conjecture = GaleShapleyMatchingDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  GaleShapleyMatchingDag.ReductionGate.reduction_gate_ok
    GaleShapleyMatchingDag.SmallOrderUpToOneStableEliminator.small_order_stable_matching_ok
    GaleShapleyMatchingDag.DeferredAcceptanceMultiAgentWitness.deferred_acceptance_n2_ok

end SharpBounds
