import W11OddCycleMaxcutC3Dag.Specs
import W11OddCycleMaxcutC3Dag.UnitSpinEdgeCutZeroOrOneWitness
import W11OddCycleMaxcutC3Dag.OddCycleMonochromaticEdgeExistenceWitness
import W11OddCycleMaxcutC3Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
import W11OddCycleMaxcutC3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 3 = s 0 →
    (∀ j ∈ Finset.range 3, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 3, ((s (j + 1) - s j) ^ 2) / 4) ≤ (2 : ℝ)

theorem target_theorem : target_conjecture :=
  W11OddCycleMaxcutC3Dag.ReductionGate.reduction_gate_ok
    W11OddCycleMaxcutC3Dag.UnitSpinEdgeCutZeroOrOneWitness.spin_cut_dichot_ok
    W11OddCycleMaxcutC3Dag.OddCycleMonochromaticEdgeExistenceWitness.odd_cycle_mono_ok
    W11OddCycleMaxcutC3Dag.ZeroTermPlusBoundedSummandsSumCapAdapter.zero_plus_unit_cap_ok

end SharpBounds
