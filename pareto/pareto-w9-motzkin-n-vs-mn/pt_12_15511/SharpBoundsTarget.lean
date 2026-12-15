import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w9-motzkin-n-vs-mn`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. Motzkin Number M_n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({5, 8, 12} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * (Nat.choose (2 * k) k / (k + 1)) : ℕ) : ℝ)

theorem target_point : pareto_pred (12) (15511) := by
  refine ⟨by norm_num, by norm_num, 12, by decide, by norm_num, ?_⟩
  have count_eq : (∑ k ∈ Finset.range (12 / 2 + 1),
      Nat.choose 12 (2 * k) * (Nat.choose (2 * k) k / (k + 1))) = 15511 := by
    decide +kernel
  rw [count_eq]
  norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
