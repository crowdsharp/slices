/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-am-hm-ratio-floor-one/ (exclude .lake/) -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Two-Variable AM-to-HM Product Floor ((a + b)(1/a + 1/b) ≥ C = 4) (`w6-am-hm-ratio-floor-one`):
    Exact sharp minimum 4 of (a + b)(1/a + 1/b) over positive reals, equivalent to AM ≥ HM. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (a b : ℝ), 0 < a → 0 < b → C ≤ (a + b) * (1 / a + 1 / b)



theorem target_bound : target_pred 4 := by
  refine ⟨by norm_num, fun a b ha hb => ?_⟩
  have h : 0 < a*b := mul_pos ha hb
  calc
    4 ≤ (a+b)^2 / (a*b) := (le_div_iff₀ h).2 (by nlinarith [sq_nonneg (a-b)])
    _ = (a+b) * (1/a + 1/b) := by field_simp; ring

end SharpBounds

#print axioms SharpBounds.target_bound
