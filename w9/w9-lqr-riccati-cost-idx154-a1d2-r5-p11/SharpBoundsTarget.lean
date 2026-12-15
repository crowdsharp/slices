import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-lqr-riccati-cost-idx154-a1d2-r5-p11/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-lqr-riccati-cost-idx154-a1d2-r5-p11` — Control Theory · Discrete Algebraic Riccati (LQR)):
    Discrete Algebraic Riccati Optimal LQR Cost Constant (Plant a = 1/2, q = 649/64, r = 5).
    Exact Discrete Algebraic Riccati fixed point P* = 11 for linear dynamics x_{t+1} = (1/2)x_t + u_t with stage weights q = 649/64, r = 5, improving the myopic 1-step lower bound q = 649/64. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (T : ℕ) (x u : ℕ → ℝ),
    (∀ t : ℕ, x (t + 1) = ((1 : ℝ) / (2 : ℝ)) * x t + u t) →
    C * (x 0) ^ 2 ≤
      (∑ t ∈ Finset.range T, (((649 : ℝ) / (64 : ℝ)) * (x t) ^ 2 + (5 : ℝ) * (u t) ^ 2)) + (11 : ℝ) * (x T) ^ 2

theorem target_bound : target_pred (11) := by
  intro T x u h
  induction T with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
  | succ T ih =>
    rw [Finset.sum_range_succ, h T]
    nlinarith only [ih, sq_nonneg (u T + (11/32 : ℝ)*x T)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
