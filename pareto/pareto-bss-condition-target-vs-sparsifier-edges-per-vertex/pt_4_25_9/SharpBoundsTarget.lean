import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — BSS Condition Ratio κ = (1 + ε)/(1 − ε) vs. Linear Sparsifier Edges-per-Vertex (√κ + 1)² / (√κ − 1)² (`pareto-bss-condition-target-vs-sparsifier-edges-per-vertex`):
    2D condition-number root s = √κ ∈ {2, 3, 4} vs. exact BSS barrier edges-per-vertex multiplier ((s+1)/(s−1))². -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ (25 : ℝ) / 9 ≤ y ∧
  ∃ s : ℕ, 2 ≤ s ∧ s ≤ 4 ∧
    (s : ℝ) ≤ x ∧ (((s + 1 : ℕ) : ℝ) / ((s - 1 : ℕ) : ℝ)) ^ 2 ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (4) (25/9) := by
  refine ⟨by norm_num,by norm_num,4,by decide,by decide,?_,?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
