import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under po/b68-power-mean-m2-m4-n2/ (exclude .lake/) -/


namespace SharpBounds

/-- 2-term `M_2 ≤ M_4` power mean inequality `((a^2 + b^2)/2)^2 ≤ C * ((a^4 + b^4)/2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ, ((a ^ 2 + b ^ 2) / 2) ^ 2 ≤ C * ((a ^ 4 + b ^ 4) / 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a b
  rw [one_mul]
  nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
