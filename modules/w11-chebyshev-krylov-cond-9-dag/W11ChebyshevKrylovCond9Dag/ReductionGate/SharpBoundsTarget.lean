import W11ChebyshevKrylovCond9Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W11ChebyshevKrylovCond9Dag.ReductionGate


theorem reduction_gate_ok : W11ChebyshevKrylovCond9Dag.Specs.ReductionGateSpec := by
  intro hmap hdeg hexp
  refine ⟨(-10 : ℝ) / 17, (1 : ℝ) / 17, ?_⟩
  intro x hx₁ hx₂
  obtain ⟨hlo, hhi⟩ := hmap x hx₁ hx₂
  have hn : (0 : ℝ) ≤ 8 / 17 := by norm_num
  rw [hexp x, abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (hdeg _ hlo hhi)

end W11ChebyshevKrylovCond9Dag.ReductionGate
