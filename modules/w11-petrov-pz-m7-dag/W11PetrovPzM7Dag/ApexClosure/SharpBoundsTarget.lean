import W11PetrovPzM7Dag.Specs
import W11PetrovPzM7Dag.ShiftedHalfMeanPositiveTailLowerWitness
import W11PetrovPzM7Dag.SubsetWeightedCauchySchwarzWitness
import W11PetrovPzM7Dag.ShiftedSecondMomentQuarterEnvelopeAdapter
import W11PetrovPzM7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (7 : ℝ) →
    ((1 : ℝ) / (25 : ℝ)) ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => ((1 : ℝ) / 2) < x i), w i)

theorem target_theorem : target_conjecture :=
  W11PetrovPzM7Dag.ReductionGate.reduction_gate_ok
    W11PetrovPzM7Dag.ShiftedHalfMeanPositiveTailLowerWitness.shifted_half_tail_ok
    W11PetrovPzM7Dag.SubsetWeightedCauchySchwarzWitness.subset_weighted_cs_ok
    W11PetrovPzM7Dag.ShiftedSecondMomentQuarterEnvelopeAdapter.shifted_moment_quarter_ok

end SharpBounds
