import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w7-robbins-n-vs-factor`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Robbins–Stirling Factor e^{1/(12n+1)} -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({1, 5, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ Real.exp (1 / (12 * (n : ℝ) + 1)) ≤ y

theorem target_point : pareto_pred (10) (10082987077563737554304729/10000000000000000000000000) := by
  refine ⟨by norm_num, by norm_num, 10, by decide, by norm_num, ?_⟩
  rw [show (1 : ℝ) / (12 * ((10 : ℕ) : ℝ) + 1) = 1 / 121 by norm_num]
  refine (Real.exp_bound' (x := (1 : ℝ) / 121) (by norm_num) (by norm_num) (n := 16)
    (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
