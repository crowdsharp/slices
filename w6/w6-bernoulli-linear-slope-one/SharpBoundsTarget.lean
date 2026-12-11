/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-bernoulli-linear-slope-one/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Linear Slope in Bernoulli's Inequality ((1 + x)^n ≥ 1 + C · n x for x ≥ 0, C = 1) (`w6-bernoulli-linear-slope-one`):
    Exact sharp linear coefficient C = 1 in Bernoulli's inequality (attained at n = 1 and as x → 0⁺). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (x : ℝ), 0 ≤ x → 1 + C * (n : ℝ) * x ≤ (1 + x) ^ n



theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, fun n x hx => ?_⟩
  simpa only [one_mul] using (one_add_mul_le_pow (show -2 ≤ x by linarith only [hx]) n)

end SharpBounds

#print axioms SharpBounds.target_bound
