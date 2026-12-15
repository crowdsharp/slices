import W11OddCycleMaxcutC19Dag.Specs
import W11OddCycleMaxcutC19Dag.UnitSpinEdgeCutZeroOrOneWitness
import W11OddCycleMaxcutC19Dag.OddCycleMonochromaticEdgeExistenceWitness
import W11OddCycleMaxcutC19Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
import W11OddCycleMaxcutC19Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 19 = s 0 →
    (∀ j ∈ Finset.range 19, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 19, ((s (j + 1) - s j) ^ 2) / 4) ≤ (18 : ℝ)

theorem target_theorem : target_conjecture :=
  W11OddCycleMaxcutC19Dag.ReductionGate.reduction_gate_ok
    W11OddCycleMaxcutC19Dag.UnitSpinEdgeCutZeroOrOneWitness.spin_cut_dichot_ok
    W11OddCycleMaxcutC19Dag.OddCycleMonochromaticEdgeExistenceWitness.odd_cycle_mono_ok
    W11OddCycleMaxcutC19Dag.ZeroTermPlusBoundedSummandsSumCapAdapter.zero_plus_unit_cap_ok

end SharpBounds
