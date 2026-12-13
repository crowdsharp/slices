import W9ShiftedQuadCutoff10Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace W9ShiftedQuadCutoff10Dag.ReductionGate


theorem reduction_gate_ok : W9ShiftedQuadCutoff10Dag.Specs.ReductionGateSpec := by
  intro fraction telescope envelope M
  by_cases h : M < 11
  · exact envelope.1 M h
  · calc
      _ = (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 11 M, ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun m hm => fraction m (Finset.mem_Icc.mp hm).1)
      _ ≤ _ := by
        rw [telescope M (Nat.le_of_not_gt h)]
        exact envelope.2 M

end W9ShiftedQuadCutoff10Dag.ReductionGate
