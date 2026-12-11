import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kk/b63-kkt-quadratic-equality-opt/ (exclude .lake/) -/


namespace SharpBounds

/-- KKT minimum-norm hyperplane distance bound: `a1*x1 + a2*x2 = b → x1^2 + x2^2 ≥ C * b^2 / (a1^2 + a2^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a1 a2 x1 x2 b : ℝ, 0 < a1 ^ 2 + a2 ^ 2 → a1 * x1 + a2 * x2 = b →
    C * (b ^ 2 / (a1 ^ 2 + a2 ^ 2)) ≤ x1 ^ 2 + x2 ^ 2

theorem target_bound : target_pred (1) := by
  intro a1 a2 x1 x2 b ha h
  rw [one_mul,div_le_iff₀ ha,←h]
  nlinarith only [sq_nonneg (a1*x2-a2*x1)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
