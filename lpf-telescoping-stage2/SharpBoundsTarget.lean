import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds
def LPFTelescopingBound (C actual : ℝ) : Prop :=
  actual ≤ C
end SharpBounds

namespace SharpBounds

/-- The Stage-2 exponent for the wheel 30 and least prime factor 5. -/
noncomputable def stage2_exponent : ℝ := (-2 / 3 : ℝ) + (2 / 15 : ℝ)

theorem stage2_exponent_exact : stage2_exponent = (-8 / 15 : ℝ) := by
  norm_num [stage2_exponent]

theorem target_bound : LPFTelescopingBound (-8 / 15 : ℝ) stage2_exponent :=
  stage2_exponent_exact.le

end SharpBounds

#print axioms SharpBounds.target_bound
