import W11PetrovPzM2Dag.Specs
import W11PetrovPzM2Dag.ShiftedHalfMeanPositiveTailLowerWitness
import W11PetrovPzM2Dag.SubsetWeightedCauchySchwarzWitness
import W11PetrovPzM2Dag.ShiftedSecondMomentQuarterEnvelopeAdapter
import W11PetrovPzM2Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (2 : ℝ) →
    ((1 : ℝ) / (5 : ℝ)) ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => ((1 : ℝ) / 2) < x i), w i)

theorem target_theorem : target_conjecture :=
  W11PetrovPzM2Dag.ReductionGate.reduction_gate_ok
    W11PetrovPzM2Dag.ShiftedHalfMeanPositiveTailLowerWitness.shifted_half_tail_ok
    W11PetrovPzM2Dag.SubsetWeightedCauchySchwarzWitness.subset_weighted_cs_ok
    W11PetrovPzM2Dag.ShiftedSecondMomentQuarterEnvelopeAdapter.shifted_moment_quarter_ok

end SharpBounds
