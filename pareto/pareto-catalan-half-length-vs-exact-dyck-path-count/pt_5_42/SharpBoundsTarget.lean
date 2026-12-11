import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Dyck Semi-Length n vs. Exact Catalan Number C_n = C(2n, n) / (n + 1) (`pareto-catalan-half-length-vs-exact-dyck-path-count`):
    2D Dyck path semi-length n ∈ {3, 4, 5} vs. exact Catalan count C_n = C(2n, n) / (n + 1). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 5 ≤ y ∧
  ∃ n : ℕ, 3 ≤ n ∧ n ≤ 5 ∧
    (n : ℝ) ≤ x ∧ y ≤ ((Nat.choose (2 * n) n / (n + 1) : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (42) := by
  refine ⟨by norm_num, by norm_num, 5, by omega, by omega, by norm_num, ?_⟩
  have h : Nat.choose (2 * 5) 5 / (5 + 1) = 42 := by decide
  rw [h] <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
