import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

set_option maxRecDepth 4096

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-catalan-growth`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Catalan Number Growth: Index n vs. log_4 C_n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ ∃ (n : ℕ), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ (4 : ℝ) ^ y ≤ ((Nat.choose (2 * n) n / (n + 1) : ℕ) : ℝ)

theorem target_point : pareto_pred (96) (89) := by
  refine ⟨by norm_num, by norm_num, 96, by decide, le_rfl, ?_⟩
  have hc : (4 : ℕ) ^ 89 ≤ Nat.choose (2 * 96) 96 / (96 + 1) := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 96 ≤ 2 * 96)]
    decide
  rw [show (89 : ℝ) = ((89 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
  exact_mod_cast hc

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
