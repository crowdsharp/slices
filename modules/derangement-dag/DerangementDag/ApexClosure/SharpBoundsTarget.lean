import DerangementDag.Specs
import DerangementDag.DerangementFirstOrderWitness
import DerangementDag.FactorialRatioStepAdapter
import DerangementDag.AlternatingSeriesAdapter
import DerangementDag.ReductionGate

open scoped Classical

namespace SharpBounds

def derangZ : ℕ → ℤ := DerangementDag.Specs.derangZ

def target_conjecture : Prop :=
  (∀ n : ℕ, 1 ≤ n → derangZ n = (n : ℤ) * derangZ (n - 1) + (-1 : ℤ) ^ n) ∧
  (∀ n : ℕ, (derangZ n : ℝ) =
    (Nat.factorial n : ℝ) * ∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k) / (Nat.factorial k : ℝ))

theorem target_theorem : target_conjecture :=
  DerangementDag.ReductionGate.reduction_gate_ok
    DerangementDag.DerangementFirstOrderWitness.derangement_first_order_ok
    DerangementDag.FactorialRatioStepAdapter.factorial_ratio_step_ok
    DerangementDag.AlternatingSeriesAdapter.alternating_series_ok

#print axioms target_theorem

end SharpBounds
