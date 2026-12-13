import W11ChebyshevKrylovCond5Dag.Specs
import Mathlib.Tactic.NormNum

namespace W11ChebyshevKrylovCond5Dag.ReductionGate

theorem reduction_gate_ok : W11ChebyshevKrylovCond5Dag.Specs.ReductionGateSpec := by
  intro hmap hcheb hidentity
  refine ⟨(-6 : ℝ) / 7, (1 : ℝ) / 7, ?_⟩
  intro x hlo hhi
  obtain ⟨hzlo, hzhi⟩ := hmap x hlo hhi
  have hpositive : 0 < (2 : ℝ) / 7 := by norm_num
  rw [hidentity x, abs_mul, abs_of_pos hpositive]
  exact mul_le_of_le_one_right hpositive.le (hcheb _ hzlo hzhi)

#print axioms reduction_gate_ok

end W11ChebyshevKrylovCond5Dag.ReductionGate
