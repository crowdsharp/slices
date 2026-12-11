/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b74-simpson-13-error-const/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Simpson's 1/3 rule Peano constant on `[-1, 1]` tested on `x^4 / 24`: `((1/3)*(1 + 0 + 1) - 2/5) / 24 = 1/90 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  |(((1 : ℝ) / 3) * (((-1 : ℝ) ^ 4) + 4 * ((0 : ℝ) ^ 4) + ((1 : ℝ) ^ 4)) - (∫ x in Set.Icc (-1 : ℝ) 1, x ^ 4)) / (24 : ℝ)| ≤ C

theorem target_bound : target_pred (1/90) := by
  unfold target_pred
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num

#print axioms target_bound

end SharpBounds
