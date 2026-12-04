import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds
def LpfTelescopingStage3Bound (C actual : ℝ) : Prop :=
  actual ≤ C
end SharpBounds

namespace SharpBounds

/-- The Stage-3 exponent for the wheel 210 and least prime factor 7. -/
noncomputable def stage3_exponent : ℝ := (-8 / 15 : ℝ) + (8 / 105 : ℝ)

theorem stage3_exponent_exact : stage3_exponent = (-16 / 35 : ℝ) := by
  norm_num [stage3_exponent]

theorem stage3_exponent_gt_neg_half : (-1 / 2 : ℝ) < stage3_exponent := by
  rw [stage3_exponent_exact]
  norm_num

theorem target_bound : LpfTelescopingStage3Bound (-16 / 35 : ℝ) stage3_exponent :=
  stage3_exponent_exact.le

end SharpBounds

#print axioms SharpBounds.target_bound
