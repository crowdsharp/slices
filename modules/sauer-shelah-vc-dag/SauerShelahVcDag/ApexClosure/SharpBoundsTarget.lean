import SauerShelahVcDag.Specs
import SauerShelahVcDag.ZeroVcDimAtMostOneSetEliminator
import SauerShelahVcDag.PascalBinomialPrefixSumAdapter
import SauerShelahVcDag.SauerShelahShiftInductionWitness
import SauerShelahVcDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n d : ℕ) (F : Finset (Finset (Fin n))),
    (¬ ∃ S : Finset (Fin n), S.card = d + 1 ∧ ∀ T : Finset (Fin n), T ⊆ S → ∃ A ∈ F, A ∩ S = T) →
    F.card ≤ ∑ k ∈ Finset.range (d + 1), Nat.choose n k

example : target_conjecture = SauerShelahVcDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  SauerShelahVcDag.ReductionGate.reduction_gate_ok
    SauerShelahVcDag.ZeroVcDimAtMostOneSetEliminator.zero_vc_dim_one_ok
    SauerShelahVcDag.PascalBinomialPrefixSumAdapter.pascal_prefix_sum_ok
    SauerShelahVcDag.SauerShelahShiftInductionWitness.sauer_shelah_shift_ok

end SharpBounds
