import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w2-legendre-2-n-vs-val`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Factorial n vs. 2-Adic Valuation v₂(n!) Frontier -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  16 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({16, 32, 64, 128} : Finset ℕ), x ≤ (n : ℝ) ∧ y ≤ ((∑ j ∈ Finset.Icc 1 8, n / 2 ^ j : ℕ) : ℝ)

theorem target_point : pareto_pred (128) (127) := by
  refine ⟨by norm_num, by norm_num, 128, by decide, le_rfl, ?_⟩
  have h : (∑ j ∈ Finset.Icc (1 : ℕ) 8, 128 / (2 ^ j) : ℕ) = 127 := by decide +kernel
  rw [h]
  norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
