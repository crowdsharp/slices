import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Schwarzschild Orbits Frontier: Photon Sphere r_ph/r_s (c₁) vs. ISCO r_ISCO/r_s (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → c1 ≤ (3 * M) / (2 * M) ∧ c2 ≤ (6 * M) / (2 * M)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (3/2) (3) := by
  intro M hM
  constructor
  · apply le_of_eq
    field_simp [hM.ne'] <;> norm_num
  · apply le_of_eq
    field_simp [hM.ne'] <;> norm_num

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
