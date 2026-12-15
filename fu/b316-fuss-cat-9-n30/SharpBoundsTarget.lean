import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b316-fuss-cat-9-n30/ (exclude .lake/) -/


namespace SharpBounds

/-- 9-ary Fuss–Catalan C^(9)_30 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (9 * 30) 30) : ℝ) / ((8 * 30 + 1) : ℝ))

theorem target_bound : target_pred (25619240084903480266872020870872303440) := by
  unfold target_pred
  have hbin : Nat.choose (9 * 30) 30 = 6174236860461738744316157029880225129040 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [hbin]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
