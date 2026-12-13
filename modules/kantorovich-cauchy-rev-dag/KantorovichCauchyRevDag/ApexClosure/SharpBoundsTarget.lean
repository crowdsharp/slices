import KantorovichCauchyRevDag.Specs
import KantorovichCauchyRevDag.ReciprocalSecantChordIntervalAdapter
import KantorovichCauchyRevDag.WeightedReciprocalLinearUpperWitness
import KantorovichCauchyRevDag.AmGmQuarterSumSqProductCapAdapter
import KantorovichCauchyRevDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (lam w : Fin n → ℝ) (m M : ℝ),
    1 ≤ n → 0 < m → m ≤ M →
    (∀ i : Fin n, m ≤ lam i ∧ lam i ≤ M) →
    (∀ i : Fin n, 0 ≤ w i) → (∑ i : Fin n, w i = 1) →
    (∑ i : Fin n, w i * lam i) * (∑ i : Fin n, w i / lam i) ≤ ((M + m) ^ 2) / (4 * m * M)

example : target_conjecture = KantorovichCauchyRevDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
KantorovichCauchyRevDag.ReductionGate.reduction_gate_ok
    KantorovichCauchyRevDag.ReciprocalSecantChordIntervalAdapter.recip_secant_chord_ok
    KantorovichCauchyRevDag.WeightedReciprocalLinearUpperWitness.weighted_recip_lin_ok
    KantorovichCauchyRevDag.AmGmQuarterSumSqProductCapAdapter.amgm_quarter_prod_ok

end SharpBounds
