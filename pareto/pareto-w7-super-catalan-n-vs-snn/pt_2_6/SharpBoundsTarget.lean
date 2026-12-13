import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w7-super-catalan-n-vs-snn`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Index n vs. Diagonal Super-Catalan S(n, n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({2, 4, 6} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ (((Nat.factorial (2 * n) * Nat.factorial (2 * n)) / (Nat.factorial n * Nat.factorial n * Nat.factorial (2 * n)) : ℕ) : ℝ)

theorem target_point : pareto_pred (2) (6) := by
  refine ⟨by norm_num, by norm_num, 2, by decide, by norm_num, ?_⟩
  norm_num [Nat.factorial]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
