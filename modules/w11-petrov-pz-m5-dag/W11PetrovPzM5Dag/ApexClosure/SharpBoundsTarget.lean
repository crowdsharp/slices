import W11PetrovPzM5Dag.Specs
import W11PetrovPzM5Dag.ShiftedHalfMeanPositiveTailLowerWitness
import W11PetrovPzM5Dag.SubsetWeightedCauchySchwarzWitness
import W11PetrovPzM5Dag.ShiftedSecondMomentQuarterEnvelopeAdapter
import W11PetrovPzM5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (5 : ℝ) →
    ((1 : ℝ) / (17 : ℝ)) ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => ((1 : ℝ) / 2) < x i), w i)

theorem target_theorem : target_conjecture :=
  W11PetrovPzM5Dag.ReductionGate.reduction_gate_ok
    W11PetrovPzM5Dag.ShiftedHalfMeanPositiveTailLowerWitness.shifted_half_tail_ok
    W11PetrovPzM5Dag.SubsetWeightedCauchySchwarzWitness.subset_weighted_cs_ok
    W11PetrovPzM5Dag.ShiftedSecondMomentQuarterEnvelopeAdapter.shifted_moment_quarter_ok

end SharpBounds
