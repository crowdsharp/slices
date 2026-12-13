import W11OddCycleMaxcutC21Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W11OddCycleMaxcutC21Dag.UnitSpinEdgeCutZeroOrOneWitness


theorem spin_cut_dichot_ok : W11OddCycleMaxcutC21Dag.Specs.UnitSpinEdgeCutZeroOrOneWitnessSpec := by
  intro s hclose hunit j hj
  have hn : s (j + 1) = 1 ∨ s (j + 1) = -1 := by
    by_cases hi : j + 1 < 21
    · exact hunit (j + 1) (Finset.mem_range.mpr hi)
    · have heq : j + 1 = 21 :=
        Nat.le_antisymm (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (Nat.le_of_not_gt hi)
      rw [heq, hclose]
      exact hunit 0 (by decide)
  rcases hunit j hj with h | h <;> rcases hn with hn | hn <;>
    norm_num [h, hn]

end W11OddCycleMaxcutC21Dag.UnitSpinEdgeCutZeroOrOneWitness
