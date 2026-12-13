import W11PetrovPzM6Dag.Specs
import W11PetrovPzM6Dag.ShiftedHalfMeanPositiveTailLowerWitness
import W11PetrovPzM6Dag.SubsetWeightedCauchySchwarzWitness
import W11PetrovPzM6Dag.ShiftedSecondMomentQuarterEnvelopeAdapter
import W11PetrovPzM6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (6 : ℝ) →
    ((1 : ℝ) / (21 : ℝ)) ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => ((1 : ℝ) / 2) < x i), w i)

theorem target_theorem : target_conjecture :=
  W11PetrovPzM6Dag.ReductionGate.reduction_gate_ok
    W11PetrovPzM6Dag.ShiftedHalfMeanPositiveTailLowerWitness.shifted_half_tail_ok
    W11PetrovPzM6Dag.SubsetWeightedCauchySchwarzWitness.subset_weighted_cs_ok
    W11PetrovPzM6Dag.ShiftedSecondMomentQuarterEnvelopeAdapter.shifted_moment_quarter_ok

end SharpBounds
