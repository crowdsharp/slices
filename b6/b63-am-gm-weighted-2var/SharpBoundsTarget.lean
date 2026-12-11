/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/am/b63-am-gm-weighted-2var/ (exclude .lake/) -/

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Weighted AM-GM inequality: `x^α * y^(1 - α) ≤ C * (α * x + (1 - α) * y)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y α : ℝ, 0 < x → 0 < y → 0 ≤ α → α ≤ 1 →
    x ^ α * y ^ (1 - α) ≤ C * (α * x + (1 - α) * y)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro x y α hx hy hα hα₁
  simpa only [one_mul] using
    Real.geom_mean_le_arith_mean2_weighted hα (sub_nonneg.mpr hα₁) hx.le hy.le (by ring)

#print axioms target_bound

end SharpBounds
