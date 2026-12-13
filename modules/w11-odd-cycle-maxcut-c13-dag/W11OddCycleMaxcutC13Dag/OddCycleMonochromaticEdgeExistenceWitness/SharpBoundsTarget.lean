import W11OddCycleMaxcutC13Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W11OddCycleMaxcutC13Dag.OddCycleMonochromaticEdgeExistenceWitness


theorem odd_cycle_mono_ok : W11OddCycleMaxcutC13Dag.Specs.OddCycleMonochromaticEdgeExistenceWitnessSpec := by
  intro s hclose hunit
  by_contra hnone
  have hflip (j : ℕ) (hj : j ∈ Finset.range 13) : s (j + 1) = -s j := by
    have he : s (j + 1) ≠ s j := fun h => hnone ⟨j, hj, h⟩
    have hn : s (j + 1) = 1 ∨ s (j + 1) = -1 := by
      by_cases hi : j + 1 < 13
      · exact hunit (j + 1) (Finset.mem_range.mpr hi)
      · have heq : j + 1 = 13 :=
          Nat.le_antisymm (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (Nat.le_of_not_gt hi)
        rw [heq, hclose]
        exact hunit 0 (by decide)
    rcases hunit j hj with h | h <;> rcases hn with hn | hn <;>
      simp_all
  have halt (j : ℕ) (hj : j ≤ 13) : s j = (-1 : ℝ) ^ j * s 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : j < 13 := lt_of_lt_of_le (Nat.lt_succ_self j) hj
      rw [hflip j (Finset.mem_range.mpr hlt), ih (Nat.le_of_lt hlt)]
      simp [pow_succ]
  have hend := halt 13 le_rfl
  rcases hunit 0 (by decide) with h0 | h0 <;> rw [hclose, h0] at hend <;> norm_num at hend

end W11OddCycleMaxcutC13Dag.OddCycleMonochromaticEdgeExistenceWitness
