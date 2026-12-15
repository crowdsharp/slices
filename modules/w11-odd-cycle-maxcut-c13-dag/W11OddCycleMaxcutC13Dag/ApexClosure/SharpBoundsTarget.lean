import W11OddCycleMaxcutC13Dag.Specs
import W11OddCycleMaxcutC13Dag.UnitSpinEdgeCutZeroOrOneWitness
import W11OddCycleMaxcutC13Dag.OddCycleMonochromaticEdgeExistenceWitness
import W11OddCycleMaxcutC13Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
import W11OddCycleMaxcutC13Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 13 = s 0 →
    (∀ j ∈ Finset.range 13, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 13, ((s (j + 1) - s j) ^ 2) / 4) ≤ (12 : ℝ)

theorem target_theorem : target_conjecture :=
  W11OddCycleMaxcutC13Dag.ReductionGate.reduction_gate_ok
    W11OddCycleMaxcutC13Dag.UnitSpinEdgeCutZeroOrOneWitness.spin_cut_dichot_ok
    W11OddCycleMaxcutC13Dag.OddCycleMonochromaticEdgeExistenceWitness.odd_cycle_mono_ok
    W11OddCycleMaxcutC13Dag.ZeroTermPlusBoundedSummandsSumCapAdapter.zero_plus_unit_cap_ok

end SharpBounds
