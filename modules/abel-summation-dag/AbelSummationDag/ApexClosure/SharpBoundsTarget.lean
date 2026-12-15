import AbelSummationDag.Specs
import AbelSummationDag.PartialSumStepAdapter
import AbelSummationDag.SingleStepByPartsAdapter
import AbelSummationDag.AbelOscillationEnvelopeWitness
import AbelSummationDag.ReductionGate

open scoped Classical

namespace SharpBounds

noncomputable def partialSumSeq (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), a j

def target_conjecture : Prop :=
  ∀ (n : ℕ) (a b : ℕ → ℝ),
    (∑ k ∈ Finset.range (n + 1), a k * b k) =
      partialSumSeq a n * b n -
        ∑ k ∈ Finset.range n, partialSumSeq a k * (b (k + 1) - b k)

theorem target_theorem : target_conjecture :=
  AbelSummationDag.ReductionGate.reduction_gate_ok
    AbelSummationDag.PartialSumStepAdapter.partial_sum_step_ok
    AbelSummationDag.SingleStepByPartsAdapter.single_step_by_parts_ok
    AbelSummationDag.AbelOscillationEnvelopeWitness.abel_oscillation_envelope_ok

#print axioms target_theorem

end SharpBounds
