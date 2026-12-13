import W11ChebyshevKrylovCond2Dag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace W11ChebyshevKrylovCond2Dag.ReductionGate

theorem reduction_gate_ok : W11ChebyshevKrylovCond2Dag.Specs.ReductionGateSpec := by
  intro hmap hcheb hidentity
  refine ⟨(-24 : ℝ) / 17, (8 : ℝ) / 17, ?_⟩
  intro x hlo hhi
  obtain ⟨hzlo, hzhi⟩ := hmap x hlo hhi
  have hpositive : 0 < (1 : ℝ) / 17 := by norm_num
  rw [hidentity x, abs_mul, abs_of_pos hpositive]
  exact mul_le_of_le_one_right hpositive.le (hcheb _ hzlo hzhi)

#print axioms reduction_gate_ok

end W11ChebyshevKrylovCond2Dag.ReductionGate
