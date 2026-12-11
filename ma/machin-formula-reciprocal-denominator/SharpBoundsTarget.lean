/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/machin-formula-reciprocal-denominator/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Reciprocal Integer Slope m = 239 in Machin's Formula 4 arctan(1/5) − arctan(1/m) = π / 4 (`machin-formula-reciprocal-denominator`):
    Exact integer denominator 239 in Machin's formula for π / 4. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 239 ∧ ((120 : ℝ) / 119 - 1 / 239) / (1 + ((120 : ℝ) / 119) * (1 / 239)) = 1

theorem target_bound : target_prop 239 := by
  norm_num [target_prop]

end SharpBounds

#print axioms SharpBounds.target_bound
