import W11ChebyshevKrylovCond6Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W11ChebyshevKrylovCond6Dag.ReductionGate


theorem reduction_gate_ok : W11ChebyshevKrylovCond6Dag.Specs.ReductionGateSpec := by
  intro hmap hdeg hexp
  refine ⟨(-56 : ℝ) / 73, (8 : ℝ) / 73, ?_⟩
  intro x hx₁ hx₂
  obtain ⟨hlo, hhi⟩ := hmap x hx₁ hx₂
  have hn : (0 : ℝ) ≤ 25 / 73 := by norm_num
  rw [hexp x, abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (hdeg _ hlo hhi)

end W11ChebyshevKrylovCond6Dag.ReductionGate
