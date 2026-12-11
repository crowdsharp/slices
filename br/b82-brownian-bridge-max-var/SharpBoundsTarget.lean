import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under br/b82-brownian-bridge-max-var/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum variance of standard Brownian bridge on `[0, 1]`: `t * (1 - t) ≤ C` (`1/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * (1 - t) ≤ C

theorem target_bound : target_pred (1/4) := by
  intro t _ _
  nlinarith [sq_nonneg (t - 1 / 2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
