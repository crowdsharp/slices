import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Cube Dimension n vs. Middle-Layer Sperner Width C(n, ⌊n/2⌋) (`pareto-w7-dedekind-n-vs-sperner-layer`):
    2D dimension n ∈ {2, 3, 4, 5, 6} vs. middle-layer Sperner width C(n, ⌊n/2⌋). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧ ∃ n : ℕ, 2 ≤ n ∧ n ≤ 6 ∧ (n : ℝ) ≤ x ∧ y ≤ (Nat.choose n (n / 2) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (6) (20) := by
  refine ⟨by norm_num, by norm_num, 6, by norm_num, le_rfl, by norm_num, ?_⟩
  have h : Nat.choose 6 3 = 20 := by decide
  norm_num [h]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
