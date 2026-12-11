/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b74-gauss-legendre-3pt-x6-err/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- 3-point Gauss–Legendre error constant on `[-1, 1]` tested on `x^6 / 720`: `(2/7 - (10/9)*(3/5)^3) / 720 = 1/15750 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let q : ℝ := ((5 : ℝ) / 9) * (-Real.sqrt (3 / 5)) ^ 6 + ((8 : ℝ) / 9) * (0 : ℝ) ^ 6 + ((5 : ℝ) / 9) * (Real.sqrt (3 / 5)) ^ 6
  |((∫ x in Set.Icc (-1 : ℝ) 1, x ^ 6) - q) / (Nat.factorial 6 : ℝ)| ≤ C

theorem target_bound : target_pred (1/15750) := by
  let r := Real.sqrt (3 / 5)
  have hr : r^2 = 3/5 := Real.sq_sqrt (by norm_num)
  change |((∫ x in Set.Icc (-1 : ℝ) 1, x^6) - ((5/9)*(-r)^6 + (8/9)*(0:ℝ)^6 + (5/9)*r^6)) /
      (Nat.factorial 6 : ℝ)| ≤ 1/15750
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow,
    show (5/9)*(-r)^6 + (8/9)*(0:ℝ)^6 + (5/9)*r^6 = (10/9)*(r^2)^3 by ring, hr]
  norm_num [Nat.factorial]

#print axioms target_bound

end SharpBounds
