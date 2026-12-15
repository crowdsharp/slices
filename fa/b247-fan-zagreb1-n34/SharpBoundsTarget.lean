import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fa/b247-fan-zagreb1-n34/ (exclude .lake/) -/


namespace SharpBounds

/-- Fan Graph F_n First Zagreb Index M₁(F_n) at n = 34 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((34 : ℝ) ^ 2 + 9 * (34 : ℝ) - 10)

theorem target_bound : target_pred (1452) := by
  have exactValue : (((34 : ℝ) ^ 2 + 9 * (34 : ℝ) - 10) : ℝ) = (1452 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (1452 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
