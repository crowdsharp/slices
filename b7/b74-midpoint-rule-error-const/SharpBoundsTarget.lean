/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b74-midpoint-rule-error-const/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Midpoint rule error constant on `[0, 1]` for `f(x) = x^2 / 2`: `1/6 - 1/8 = 1/24 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  |(∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 / 2) - ((1 : ℝ) / 2) ^ 2 / 2| ≤ C

theorem target_bound : target_pred (1/24) := by
  unfold target_pred
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), intervalIntegral.integral_div, integral_pow]
  norm_num

#print axioms target_bound

end SharpBounds
