import W11OddCycleMaxcutC7Dag.Specs
import W11OddCycleMaxcutC7Dag.UnitSpinEdgeCutZeroOrOneWitness
import W11OddCycleMaxcutC7Dag.OddCycleMonochromaticEdgeExistenceWitness
import W11OddCycleMaxcutC7Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
import W11OddCycleMaxcutC7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 7 = s 0 →
    (∀ j ∈ Finset.range 7, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 7, ((s (j + 1) - s j) ^ 2) / 4) ≤ (6 : ℝ)

theorem target_theorem : target_conjecture :=
  W11OddCycleMaxcutC7Dag.ReductionGate.reduction_gate_ok
    W11OddCycleMaxcutC7Dag.UnitSpinEdgeCutZeroOrOneWitness.spin_cut_dichot_ok
    W11OddCycleMaxcutC7Dag.OddCycleMonochromaticEdgeExistenceWitness.odd_cycle_mono_ok
    W11OddCycleMaxcutC7Dag.ZeroTermPlusBoundedSummandsSumCapAdapter.zero_plus_unit_cap_ok

end SharpBounds
