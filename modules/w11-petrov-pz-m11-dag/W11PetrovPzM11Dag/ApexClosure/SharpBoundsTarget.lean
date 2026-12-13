import W11PetrovPzM11Dag.Specs
import W11PetrovPzM11Dag.ShiftedHalfMeanPositiveTailLowerWitness
import W11PetrovPzM11Dag.SubsetWeightedCauchySchwarzWitness
import W11PetrovPzM11Dag.ShiftedSecondMomentQuarterEnvelopeAdapter
import W11PetrovPzM11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (11 : ℝ) →
    ((1 : ℝ) / (41 : ℝ)) ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => ((1 : ℝ) / 2) < x i), w i)

theorem target_theorem : target_conjecture :=
  W11PetrovPzM11Dag.ReductionGate.reduction_gate_ok
    W11PetrovPzM11Dag.ShiftedHalfMeanPositiveTailLowerWitness.shifted_half_tail_ok
    W11PetrovPzM11Dag.SubsetWeightedCauchySchwarzWitness.subset_weighted_cs_ok
    W11PetrovPzM11Dag.ShiftedSecondMomentQuarterEnvelopeAdapter.shifted_moment_quarter_ok

end SharpBounds
