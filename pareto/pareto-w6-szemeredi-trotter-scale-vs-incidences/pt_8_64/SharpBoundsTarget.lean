import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Balanced Point–Line Count N = |P| = |L| vs. Székely Incidence Cap 4 N^{4/3} (`pareto-w6-szemeredi-trotter-scale-vs-incidences`):
    2D balanced scale N ∈ {1, 8, 27} vs. Székely incidence cap 4 N^{4/3}. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 4 ≤ y ∧ y ≤ 4 * x ^ ((4 : ℝ) / 3)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (8) (64) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hp : (8 : ℝ) ^ ((4 : ℝ)/3) = 16 := by
    rw [show (8 : ℝ) = (2 : ℝ)^3 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [show ((3 : ℕ) : ℝ) * ((4 : ℝ)/3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hp]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
