import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-lqr-riccati-cost-idx192-a2d3-r2-p17/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-lqr-riccati-cost-idx192-a2d3-r2-p17` — Control Theory · Discrete Algebraic Riccati (LQR)):
    Discrete Algebraic Riccati Optimal LQR Cost Constant (Plant a = 2/3, q = 2771/171, r = 2).
    Exact Discrete Algebraic Riccati fixed point P* = 17 for linear dynamics x_{t+1} = (2/3)x_t + u_t with stage weights q = 2771/171, r = 2, improving the myopic 1-step lower bound q = 2771/171. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (T : ℕ) (x u : ℕ → ℝ),
    (∀ t : ℕ, x (t + 1) = ((2 : ℝ) / (3 : ℝ)) * x t + u t) →
    C * (x 0) ^ 2 ≤
      (∑ t ∈ Finset.range T, (((2771 : ℝ) / (171 : ℝ)) * (x t) ^ 2 + (2 : ℝ) * (u t) ^ 2)) + (17 : ℝ) * (x T) ^ 2

theorem target_bound : target_pred (17) := by
  intro T x u h
  induction T with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
  | succ T ih =>
    rw [Finset.sum_range_succ, h T]
    nlinarith only [ih, sq_nonneg (u T + (34/57 : ℝ)*x T)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
