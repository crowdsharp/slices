import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: 2×2 Matrix Norm Frontier: Submultiplicativity c₁ vs. Trace²/Frob² c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧
  (∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    (∑ i : Fin 2, ∑ j : Fin 2, ((A * B) i j)^2) ≤
      c1 * (∑ i : Fin 2, ∑ j : Fin 2, (A i j)^2) * (∑ i : Fin 2, ∑ j : Fin 2, (B i j)^2)) ∧
  (∀ a b c d : ℝ, (a + d)^2 ≤ c2 * (a^2 + b^2 + c^2 + d^2))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred 1 2 := by
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro A B
    simp only [Matrix.mul_apply, Fin.sum_univ_two, one_mul]
    nlinarith only [
      sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0),
      sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
      sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0),
      sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1)]
  · intro a b c d
    nlinarith only [sq_nonneg (a-d),sq_nonneg b,sq_nonneg c]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
