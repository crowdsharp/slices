import W11OddCycleMaxcutC11Dag.Specs

open scoped Classical

namespace W11OddCycleMaxcutC11Dag.ReductionGate


theorem reduction_gate_ok : W11OddCycleMaxcutC11Dag.Specs.ReductionGateSpec := by
  intro hstep hmono hsum s hclose hunit
  apply hsum (fun j => (s (j + 1) - s j) ^ 2 / 4)
  · intro j hj
    rcases hstep s hclose hunit j hj with ⟨hzero, _⟩ | ⟨hone, _⟩
    · rw [hzero]
      exact zero_le_one
    · exact le_of_eq hone
  · obtain ⟨j, hj, heq⟩ := hmono s hclose hunit
    exact ⟨j, hj, by simp [heq]⟩

end W11OddCycleMaxcutC11Dag.ReductionGate
