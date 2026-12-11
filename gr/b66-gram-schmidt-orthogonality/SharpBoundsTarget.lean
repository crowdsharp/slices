import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b66-gram-schmidt-orthogonality/ (exclude .lake/) -/


namespace SharpBounds

/-- 2D Gram–Schmidt orthogonality identity: `|u1*(v1 - μ*u1) + u2*(v2 - μ*u2)| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ u1 u2 v1 v2 : ℝ, 0 < u1^2 + u2^2 →
    let μ := (u1 * v1 + u2 * v2) / (u1^2 + u2^2)
    |u1 * (v1 - μ * u1) + u2 * (v2 - μ * u2)| ≤ C

theorem target_bound : target_pred (0) := by
  intro u1 u2 v1 v2 h
  dsimp only
  have he : u1 * (v1 - (u1 * v1 + u2 * v2) / (u1^2 + u2^2) * u1) +
      u2 * (v2 - (u1 * v1 + u2 * v2) / (u1^2 + u2^2) * u2) = 0 := by
    field_simp [ne_of_gt h]
    ring
  rw [he, abs_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
