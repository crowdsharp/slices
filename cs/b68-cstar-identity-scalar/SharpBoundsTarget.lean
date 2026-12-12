import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cs/b68-cstar-identity-scalar/ (exclude .lake/) -/


namespace SharpBounds

/-- C*-algebra identity on 2×2 diagonal operators: `C * (max |a| |b|)^2 ≤ max (a^2) (b^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℝ, C * (max |a| |b|) ^ 2 ≤ max (a ^ 2) (b ^ 2)

theorem target_bound : target_pred (1) := by
  intro a b
  rw [one_mul]
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h, sq_abs]
    exact le_max_right _ _
  · rw [max_eq_left h, sq_abs]
    exact le_max_left _ _

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
