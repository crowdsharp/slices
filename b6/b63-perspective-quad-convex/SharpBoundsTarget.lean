import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b63-perspective-quad-convex/ (exclude .lake/) -/


namespace SharpBounds

/-- Perspective convexity of `x^2 / t` (Titu's lemma): `(x1 + x2)^2 / (t1 + t2) ≤ C * (x1^2 / t1 + x2^2 / t2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x1 x2 t1 t2 : ℝ, 0 < t1 → 0 < t2 →
    (x1 + x2) ^ 2 / (t1 + t2) ≤ C * (x1 ^ 2 / t1 + x2 ^ 2 / t2)

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one,?_⟩
  intro x1 x2 t1 t2 ht1 ht2
  rw [one_mul]
  have hsum : 0 < t1+t2 := add_pos ht1 ht2
  have hEq : x1^2/t1+x2^2/t2-(x1+x2)^2/(t1+t2) =
      (t2*x1-t1*x2)^2/(t1*t2*(t1+t2)) := by
    field_simp [ne_of_gt ht1,ne_of_gt ht2,ne_of_gt hsum]
    ring
  have hpos := div_nonneg (sq_nonneg (t2*x1-t1*x2))
    (mul_nonneg (mul_nonneg ht1.le ht2.le) hsum.le)
  rw [← hEq] at hpos
  exact sub_nonneg.mp hpos

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
