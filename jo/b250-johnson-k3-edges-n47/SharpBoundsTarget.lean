import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under jo/b250-johnson-k3-edges-n47/ (exclude .lake/) -/


namespace SharpBounds

/-- Johnson Graph J(n, 3) Edge Count at n = 47 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((3 : ℝ) * ((47 : ℝ) - 3) * ((Nat.choose 47 3) : ℝ) / 2)

theorem target_bound : target_pred (1070190) := by
  unfold target_pred
  have hbin : Nat.choose 47 3 = 16215 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [hbin]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
