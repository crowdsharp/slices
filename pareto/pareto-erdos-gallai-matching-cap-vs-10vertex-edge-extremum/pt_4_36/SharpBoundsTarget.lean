import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Forbidden Matching Size s + 1 on n = 10 Vertices vs. Erdős–Gallai Maximum Edge Count (`pareto-erdos-gallai-matching-cap-vs-10vertex-edge-extremum`):
    2D matching cap s ∈ {2, 3, 4} on n = 10 vertices vs. exact Erdős–Gallai k = 2 competing-extremum edge count. -/
def erdosGallai10 (s : ℕ) : ℕ :=
  max (Nat.choose (2 * s + 1) 2) (Nat.choose 10 2 - Nat.choose (10 - s) 2)

noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 17 ≤ y ∧
  ∃ s : ℕ, 2 ≤ s ∧ s ≤ 4 ∧
    (s : ℝ) ≤ x ∧ y ≤ (erdosGallai10 s : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred 4 36 := by
  refine ⟨by norm_num, by norm_num, 4, by norm_num, by norm_num, by norm_num, ?_⟩
  exact_mod_cast (show 36 ≤ erdosGallai10 4 by decide)
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
