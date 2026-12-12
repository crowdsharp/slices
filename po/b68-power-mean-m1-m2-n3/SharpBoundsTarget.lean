import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under po/b68-power-mean-m1-m2-n3/ (exclude .lake/) -/


namespace SharpBounds

/-- 3-term arithmetic-vs-quadratic mean inequality `(a+b+c)/3 ≤ C * √((a^2+b^2+c^2)/3)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c : ℝ, (a + b + c) / 3 ≤ C * Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2) / 3)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a b c
  rw [one_mul]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
