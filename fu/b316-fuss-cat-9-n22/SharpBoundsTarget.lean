import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b316-fuss-cat-9-n22/ (exclude .lake/) -/


namespace SharpBounds

/-- 9-ary Fuss–Catalan C^(9)_22 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (9 * 22) 22) : ℝ) / ((8 * 22 + 1) : ℝ))

theorem target_bound : target_pred (503283959735845213452614724) := by
  unfold target_pred
  have hbin : Nat.choose (9 * 22) 22 = 89081260873244602781112806148 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [hbin]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
