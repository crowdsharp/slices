import W11OddCycleMaxcutC17Dag.Specs
import W11OddCycleMaxcutC17Dag.UnitSpinEdgeCutZeroOrOneWitness
import W11OddCycleMaxcutC17Dag.OddCycleMonochromaticEdgeExistenceWitness
import W11OddCycleMaxcutC17Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
import W11OddCycleMaxcutC17Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 17 = s 0 →
    (∀ j ∈ Finset.range 17, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 17, ((s (j + 1) - s j) ^ 2) / 4) ≤ (16 : ℝ)

theorem target_theorem : target_conjecture :=
  W11OddCycleMaxcutC17Dag.ReductionGate.reduction_gate_ok
    W11OddCycleMaxcutC17Dag.UnitSpinEdgeCutZeroOrOneWitness.spin_cut_dichot_ok
    W11OddCycleMaxcutC17Dag.OddCycleMonochromaticEdgeExistenceWitness.odd_cycle_mono_ok
    W11OddCycleMaxcutC17Dag.ZeroTermPlusBoundedSummandsSumCapAdapter.zero_plus_unit_cap_ok

end SharpBounds
