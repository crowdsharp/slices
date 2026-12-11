import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Regularity Degree d vs. Alon–Boppana Ramanujan Ceiling 2√(d-1) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 2 < y ∧ ∀ d ∈ Set.Icc (3 : ℝ) x, 2 * Real.sqrt (d - 1) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (10) (6) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro d hd
  have hs : Real.sqrt (d-1) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hd.2]⟩
  linarith

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
