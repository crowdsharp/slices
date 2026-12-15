import W11OddCycleMaxcutC21Dag.Specs
import W11OddCycleMaxcutC21Dag.UnitSpinEdgeCutZeroOrOneWitness
import W11OddCycleMaxcutC21Dag.OddCycleMonochromaticEdgeExistenceWitness
import W11OddCycleMaxcutC21Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
import W11OddCycleMaxcutC21Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 21 = s 0 →
    (∀ j ∈ Finset.range 21, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 21, ((s (j + 1) - s j) ^ 2) / 4) ≤ (20 : ℝ)

theorem target_theorem : target_conjecture :=
  W11OddCycleMaxcutC21Dag.ReductionGate.reduction_gate_ok
    W11OddCycleMaxcutC21Dag.UnitSpinEdgeCutZeroOrOneWitness.spin_cut_dichot_ok
    W11OddCycleMaxcutC21Dag.OddCycleMonochromaticEdgeExistenceWitness.odd_cycle_mono_ok
    W11OddCycleMaxcutC21Dag.ZeroTermPlusBoundedSummandsSumCapAdapter.zero_plus_unit_cap_ok

end SharpBounds
