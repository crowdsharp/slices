import ReservoirSamplingDag.Specs
import ReservoirSamplingDag.RetainedReservoirCaseAdapter
import ReservoirSamplingDag.InsertedPredecessorCountWitness
import ReservoirSamplingDag.BinomialAbsorptionIdentityAdapter
import ReservoirSamplingDag.ReductionGate

open scoped Classical

namespace SharpBounds

noncomputable def reservoirTransitionProb (t k : ℕ) (Sprev Snext : Finset (Fin (t + 1))) : ℝ :=
  if Fin.last t ∈ Snext then
    if (Sprev ∩ Snext).card = k - 1 ∧ Fin.last t ∉ Sprev then
      ((k : ℝ) / ((t + 1 : ℕ) : ℝ)) * (1 / (k : ℝ))
    else 0
  else
    if Sprev = Snext then
      1 - ((k : ℝ) / ((t + 1 : ℕ) : ℝ))
    else 0

def target_conjecture : Prop :=
  ∀ (t k : ℕ), 1 ≤ k → k ≤ t →
    ∀ Snext : Finset (Fin (t + 1)), Snext.card = k →
      ((Finset.univ.filter (fun Sprev : Finset (Fin (t + 1)) =>
        Sprev.card = k ∧ Fin.last t ∉ Sprev)).sum
        (fun Sprev => (1 / (Nat.choose t k : ℝ)) * reservoirTransitionProb t k Sprev Snext)) =
        1 / (Nat.choose (t + 1) k : ℝ)

theorem target_theorem : target_conjecture :=
  ReservoirSamplingDag.ReductionGate.reduction_gate_ok
    ReservoirSamplingDag.RetainedReservoirCaseAdapter.retained_reservoir_case_ok
    ReservoirSamplingDag.InsertedPredecessorCountWitness.inserted_predecessor_count_ok
    ReservoirSamplingDag.BinomialAbsorptionIdentityAdapter.binomial_absorption_ok

#print axioms target_theorem

end SharpBounds
