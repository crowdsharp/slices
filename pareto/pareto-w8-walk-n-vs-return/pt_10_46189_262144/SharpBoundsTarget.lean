import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w8-walk-n-vs-return`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Half-Steps n vs. 1D Walk Return Prob u_{2n} -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ ∃ n ∈ ({2, 5, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ y ≤ ((Nat.choose (2 * n) n : ℕ) : ℝ) / ((4 ^ n : ℕ) : ℝ)

theorem target_point : pareto_pred (10) (46189/262144) := by
  refine ⟨by norm_num, by norm_num, 10, by decide, by norm_num, ?_⟩
  rw [Nat.choose_eq_factorial_div_factorial (show 10 ≤ 2 * 10 by decide)]
  norm_num [Nat.factorial]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
