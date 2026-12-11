import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ga/b83-gagliardo-nirenberg-1d/ (exclude .lake/) -/


namespace SharpBounds

/-- Sharp Young / Gagliardo–Nirenberg factor `2 * a * b ≤ C * (a^2 + b^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℝ, 2 * a * b ≤ C * (a ^ 2 + b ^ 2)

theorem target_bound : target_pred (1) := by
  intro a b
  nlinarith only [sq_nonneg (a-b)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
