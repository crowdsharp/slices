import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b316-fuss-cat-9-n26/ (exclude .lake/) -/


namespace SharpBounds

/-- 9-ary Fuss–Catalan C^(9)_26 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (9 * 26) 26) : ℝ) / ((8 * 26 + 1) : ℝ))

theorem target_bound : target_pred (111550635213448191453642858240654) := by
  unfold target_pred
  have hbin : Nat.choose (9 * 26) 26 = 23314082759610672013811357372296686 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [hbin]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
