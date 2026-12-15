import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fi/b73-fisher-ineq-symmetric/ (exclude .lake/) -/


namespace SharpBounds

/-- Fisher's inequality ratio `v ≤ b ∧ 0 < v → C ≤ b / v` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ v b : ℝ, 0 < v → v ≤ b → C ≤ b / v

theorem target_bound : target_pred (1) := by
  intro v b hv h
  exact (le_div_iff₀ hv).2 (by simpa only [one_mul] using h)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
