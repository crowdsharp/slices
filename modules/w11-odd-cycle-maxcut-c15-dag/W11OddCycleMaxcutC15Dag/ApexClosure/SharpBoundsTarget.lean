import W11OddCycleMaxcutC15Dag.Specs
import W11OddCycleMaxcutC15Dag.UnitSpinEdgeCutZeroOrOneWitness
import W11OddCycleMaxcutC15Dag.OddCycleMonochromaticEdgeExistenceWitness
import W11OddCycleMaxcutC15Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
import W11OddCycleMaxcutC15Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 15 = s 0 →
    (∀ j ∈ Finset.range 15, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 15, ((s (j + 1) - s j) ^ 2) / 4) ≤ (14 : ℝ)

theorem target_theorem : target_conjecture :=
  W11OddCycleMaxcutC15Dag.ReductionGate.reduction_gate_ok
    W11OddCycleMaxcutC15Dag.UnitSpinEdgeCutZeroOrOneWitness.spin_cut_dichot_ok
    W11OddCycleMaxcutC15Dag.OddCycleMonochromaticEdgeExistenceWitness.odd_cycle_mono_ok
    W11OddCycleMaxcutC15Dag.ZeroTermPlusBoundedSummandsSumCapAdapter.zero_plus_unit_cap_ok

end SharpBounds
