import W11OddCycleMaxcutC9Dag.Specs
import W11OddCycleMaxcutC9Dag.UnitSpinEdgeCutZeroOrOneWitness
import W11OddCycleMaxcutC9Dag.OddCycleMonochromaticEdgeExistenceWitness
import W11OddCycleMaxcutC9Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
import W11OddCycleMaxcutC9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 9 = s 0 →
    (∀ j ∈ Finset.range 9, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 9, ((s (j + 1) - s j) ^ 2) / 4) ≤ (8 : ℝ)

theorem target_theorem : target_conjecture :=
  W11OddCycleMaxcutC9Dag.ReductionGate.reduction_gate_ok
    W11OddCycleMaxcutC9Dag.UnitSpinEdgeCutZeroOrOneWitness.spin_cut_dichot_ok
    W11OddCycleMaxcutC9Dag.OddCycleMonochromaticEdgeExistenceWitness.odd_cycle_mono_ok
    W11OddCycleMaxcutC9Dag.ZeroTermPlusBoundedSummandsSumCapAdapter.zero_plus_unit_cap_ok

end SharpBounds
