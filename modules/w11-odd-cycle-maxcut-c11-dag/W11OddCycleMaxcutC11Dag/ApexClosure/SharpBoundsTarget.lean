import W11OddCycleMaxcutC11Dag.Specs
import W11OddCycleMaxcutC11Dag.UnitSpinEdgeCutZeroOrOneWitness
import W11OddCycleMaxcutC11Dag.OddCycleMonochromaticEdgeExistenceWitness
import W11OddCycleMaxcutC11Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
import W11OddCycleMaxcutC11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 11 = s 0 →
    (∀ j ∈ Finset.range 11, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 11, ((s (j + 1) - s j) ^ 2) / 4) ≤ (10 : ℝ)

theorem target_theorem : target_conjecture :=
  W11OddCycleMaxcutC11Dag.ReductionGate.reduction_gate_ok
    W11OddCycleMaxcutC11Dag.UnitSpinEdgeCutZeroOrOneWitness.spin_cut_dichot_ok
    W11OddCycleMaxcutC11Dag.OddCycleMonochromaticEdgeExistenceWitness.odd_cycle_mono_ok
    W11OddCycleMaxcutC11Dag.ZeroTermPlusBoundedSummandsSumCapAdapter.zero_plus_unit_cap_ok

end SharpBounds
