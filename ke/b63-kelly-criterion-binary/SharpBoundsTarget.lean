/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ke/b63-kelly-criterion-binary/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Kelly criterion optimal log-growth rate at `p = 3/4`, `f* = 1/2`: `C ≤ (3/4)*log(3/2) + (1/4)*log(1/2)` (`C ≈ 0.130812`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (3 : ℝ) / 4
  let f : ℝ := (1 : ℝ) / 2
  (∑ j ∈ Finset.range 25, (1 : ℕ)) = 25 ∧
  (C ≤ p * Real.log (1 + f) + (1 - p) * Real.log (1 - f))

theorem target_bound : target_pred (130812035941136/1000000000000000) := by
  refine ⟨by simp, ?_⟩
  have h := Real.sum_range_le_log_div (x:=11/43) (by norm_num) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at h
  have he : Real.log (27/16 : ℝ) = 3 * Real.log (3/2 : ℝ) + Real.log (1/2 : ℝ) := by
    rw [show (27/16 : ℝ) = (3/2 : ℝ)^3 * (1/2 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  norm_num
  linarith only [h,he]

#print axioms target_bound

end SharpBounds
