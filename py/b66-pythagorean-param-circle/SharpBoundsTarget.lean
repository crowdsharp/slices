import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under py/b66-pythagorean-param-circle/ (exclude .lake/) -/


namespace SharpBounds

/-- Rational parametrization of the unit circle: `|((1-t^2)/(1+t^2))^2 + (2*t/(1+t^2))^2 - 1| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ t : ℝ, |((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 - 1| ≤ C

theorem target_bound : target_pred (0) := by
  intro t
  have h : (1 : ℝ) + t ^ 2 ≠ 0 := by nlinarith [sq_nonneg t]
  have he : ((1-t^2)/(1+t^2))^2 + (2*t/(1+t^2))^2 - 1 = 0 := by
    field_simp [h]
    ring
  rw [he, abs_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
