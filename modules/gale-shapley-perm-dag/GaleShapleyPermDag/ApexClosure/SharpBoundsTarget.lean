import GaleShapleyPermDag.Specs
import GaleShapleyPermDag.BijectiveToPermStabilityAdapter
import GaleShapleyPermDag.SmallMarketUpToOnePermEliminator
import GaleShapleyPermDag.DeferredAcceptanceBijectiveStabilityWitness
import GaleShapleyPermDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (pRank : Fin n → Fin n → ℕ) (rRank : Fin n → Fin n → ℕ),
    (∀ i : Fin n, Function.Injective (pRank i)) →
    (∀ j : Fin n, Function.Injective (rRank j)) →
    ∃ μ : Equiv.Perm (Fin n),
      ¬ ∃ (i j : Fin n),
        pRank i j < pRank i (μ i) ∧ rRank j i < rRank j (μ.symm j)

example : target_conjecture = GaleShapleyPermDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  GaleShapleyPermDag.ReductionGate.reduction_gate_ok
    GaleShapleyPermDag.BijectiveToPermStabilityAdapter.bij_to_perm_stable_ok
    GaleShapleyPermDag.SmallMarketUpToOnePermEliminator.small_market_perm_ok
    GaleShapleyPermDag.DeferredAcceptanceBijectiveStabilityWitness.da_bijective_stable_ok

end SharpBounds
