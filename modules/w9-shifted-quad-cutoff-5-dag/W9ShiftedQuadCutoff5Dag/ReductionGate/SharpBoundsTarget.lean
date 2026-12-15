import W9ShiftedQuadCutoff5Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace W9ShiftedQuadCutoff5Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro step telescope envelope M
  by_cases h : 6 ≤ M
  · calc
      _ = ∑ m ∈ Finset.Icc 6 M, ((1 : ℝ) / 2) *
          ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 2)) :=
        Finset.sum_congr rfl (fun m hm => step m (Finset.mem_Icc.mp hm).1)
      _ ≤ _ := by
        rw [← Finset.mul_sum, telescope M h]
        exact envelope.2 M
  · exact envelope.1 M (lt_of_not_ge h)

#print axioms reduction_gate_ok
end W9ShiftedQuadCutoff5Dag.ReductionGate
