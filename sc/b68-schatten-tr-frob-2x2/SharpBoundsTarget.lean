import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sc/b68-schatten-tr-frob-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- 2×2 trace-Frobenius inequality `(Tr A)^2 ≤ C * ||A||_F^2` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c d : ℝ, (a + d) ^ 2 ≤ C * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro a b c d
  nlinarith only [sq_nonneg (a - d), sq_nonneg b, sq_nonneg c]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
