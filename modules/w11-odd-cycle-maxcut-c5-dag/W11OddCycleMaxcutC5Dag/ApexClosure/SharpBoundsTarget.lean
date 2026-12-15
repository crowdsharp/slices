import W11OddCycleMaxcutC5Dag.Specs
import W11OddCycleMaxcutC5Dag.UnitSpinEdgeCutZeroOrOneWitness
import W11OddCycleMaxcutC5Dag.OddCycleMonochromaticEdgeExistenceWitness
import W11OddCycleMaxcutC5Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
import W11OddCycleMaxcutC5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 5 = s 0 →
    (∀ j ∈ Finset.range 5, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 5, ((s (j + 1) - s j) ^ 2) / 4) ≤ (4 : ℝ)

theorem target_theorem : target_conjecture :=
  W11OddCycleMaxcutC5Dag.ReductionGate.reduction_gate_ok
    W11OddCycleMaxcutC5Dag.UnitSpinEdgeCutZeroOrOneWitness.spin_cut_dichot_ok
    W11OddCycleMaxcutC5Dag.OddCycleMonochromaticEdgeExistenceWitness.odd_cycle_mono_ok
    W11OddCycleMaxcutC5Dag.ZeroTermPlusBoundedSummandsSumCapAdapter.zero_plus_unit_cap_ok

end SharpBounds
