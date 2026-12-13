import ShapleyScarfTtcDag.Specs
import ShapleyScarfTtcDag.FiniteSubmarketTopCycleExistenceWitness
import ShapleyScarfTtcDag.TopTradingCyclesStrictCoreExistenceWitness
import ShapleyScarfTtcDag.RothPostlewaiteStrictCoreUniquenessWitness
import ShapleyScarfTtcDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (rk : Fin n → Equiv.Perm (Fin n)),
    1 ≤ n →
    ∃! σ : Equiv.Perm (Fin n),
      ∀ (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
        S.Nonempty →
        (∀ i ∈ S, τ i ∈ S) →
        (∀ i ∈ S, rk i (τ i) ≤ rk i (σ i)) →
        (∀ i ∈ S, τ i = σ i)

example : target_conjecture = ShapleyScarfTtcDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
ShapleyScarfTtcDag.ReductionGate.reduction_gate_ok
    ShapleyScarfTtcDag.TopTradingCyclesStrictCoreExistenceWitness.ttc_strict_core_exist_ok
    ShapleyScarfTtcDag.RothPostlewaiteStrictCoreUniquenessWitness.roth_postlewaite_uniq_ok

end SharpBounds
