import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cl/b68-clarkson-l4-uniform-convex/ (exclude .lake/) -/


namespace SharpBounds

/-- Clarkson's uniform convexity inequality at `p = 4`: `((a+b)/2)^4 + ((a-b)/2)^4 ≤ C * ((a^4 + b^4)/2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ, ((a + b) / 2) ^ 4 + ((a - b) / 2) ^ 4 ≤ C * ((a ^ 4 + b ^ 4) / 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a b
  nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
