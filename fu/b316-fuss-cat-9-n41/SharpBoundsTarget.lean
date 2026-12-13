import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b316-fuss-cat-9-n41/ (exclude .lake/) -/


namespace SharpBounds

/-- 9-ary Fuss–Catalan C^(9)_41 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (9 * 41) 41) : ℝ) / ((8 * 41 + 1) : ℝ))

theorem target_bound : target_pred (15994615181454642158582145460177695903280320423082614) := by
  unfold target_pred
  have h : Nat.choose (9*41) 41 = 5262228394698577270173525856398461952179225419194180006 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
