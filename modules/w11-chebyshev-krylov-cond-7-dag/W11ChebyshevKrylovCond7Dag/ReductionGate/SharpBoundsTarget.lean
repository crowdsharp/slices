import W11ChebyshevKrylovCond7Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W11ChebyshevKrylovCond7Dag.ReductionGate


theorem reduction_gate_ok : W11ChebyshevKrylovCond7Dag.Specs.ReductionGateSpec := by
  intro hmap hdeg hexp
  refine ⟨(-16 : ℝ) / 23, (2 : ℝ) / 23, ?_⟩
  intro x hx₁ hx₂
  obtain ⟨hlo, hhi⟩ := hmap x hx₁ hx₂
  have hn : (0 : ℝ) ≤ 9 / 23 := by norm_num
  rw [hexp x, abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (hdeg _ hlo hhi)

end W11ChebyshevKrylovCond7Dag.ReductionGate
