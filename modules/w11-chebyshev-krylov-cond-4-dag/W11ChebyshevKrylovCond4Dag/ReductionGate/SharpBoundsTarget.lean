import W11ChebyshevKrylovCond4Dag.Specs
import Mathlib.Tactic.NormNum

namespace W11ChebyshevKrylovCond4Dag.ReductionGate

theorem reduction_gate_ok : W11ChebyshevKrylovCond4Dag.Specs.ReductionGateSpec := by
  intro hmap hcheb hidentity
  refine ⟨(-40 : ℝ) / 41, (8 : ℝ) / 41, ?_⟩
  intro x hlo hhi
  obtain ⟨hzlo, hzhi⟩ := hmap x hlo hhi
  have hpositive : 0 < (9 : ℝ) / 41 := by norm_num
  rw [hidentity x, abs_mul, abs_of_pos hpositive]
  exact mul_le_of_le_one_right hpositive.le (hcheb _ hzlo hzhi)

#print axioms reduction_gate_ok

end W11ChebyshevKrylovCond4Dag.ReductionGate
