import CondorcetJuryDag.Specs
import CondorcetJuryDag.TwoJurorStepDifferenceAdapter
import CondorcetJuryDag.BinomialChebyshevTailWitness
import CondorcetJuryDag.ArchimedeanTailThresholdAdapter
import CondorcetJuryDag.ReductionGate

open scoped Classical

namespace SharpBounds

noncomputable def condorcetAcc (m : ℕ) (p : ℝ) : ℝ :=
  (Finset.Icc (m + 1) (2 * m + 1)).sum (fun k =>
    (Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k))

def target_conjecture : Prop :=
  ∀ (p : ℝ), 1 / 2 < p → p < 1 →
    (∀ m : ℕ, condorcetAcc m p < condorcetAcc (m + 1) p) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 - ε ≤ condorcetAcc m p)

theorem target_theorem : target_conjecture :=
  CondorcetJuryDag.ReductionGate.reduction_gate_ok
    CondorcetJuryDag.TwoJurorStepDifferenceAdapter.two_juror_step_diff_ok
    CondorcetJuryDag.BinomialChebyshevTailWitness.binomial_chebyshev_tail_ok
    CondorcetJuryDag.ArchimedeanTailThresholdAdapter.archimedean_tail_threshold_ok

#print axioms target_theorem

end SharpBounds
