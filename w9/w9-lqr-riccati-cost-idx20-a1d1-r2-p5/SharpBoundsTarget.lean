import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-lqr-riccati-cost-idx20-a1d1-r2-p5/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-lqr-riccati-cost-idx20-a1d1-r2-p5` — Control Theory · Discrete Algebraic Riccati (LQR)):
    Discrete Algebraic Riccati Optimal LQR Cost Constant (Plant a = 1, q = 25/7, r = 2).
    Exact Discrete Algebraic Riccati fixed point P* = 5 for linear dynamics x_{t+1} = (1)x_t + u_t with stage weights q = 25/7, r = 2, improving the myopic 1-step lower bound q = 25/7. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (T : ℕ) (x u : ℕ → ℝ),
    (∀ t : ℕ, x (t + 1) = (1 : ℝ) * x t + u t) →
    C * (x 0) ^ 2 ≤
      (∑ t ∈ Finset.range T, (((25 : ℝ) / (7 : ℝ)) * (x t) ^ 2 + (2 : ℝ) * (u t) ^ 2)) + (5 : ℝ) * (x T) ^ 2

theorem target_bound : target_pred (5) := by
  intro T x u hd
  let F (t : ℕ) : ℝ := -(5 : ℝ)*(x t)^2
  have hstep (t : ℕ) : F (t+1) - F t ≤
      (25/7 : ℝ)*(x t)^2 + (2 : ℝ)*(u t)^2 := by
    dsimp only [F]
    rw [hd t, one_mul]
    nlinarith only [sq_nonneg (u t + (5/7 : ℝ)*x t)]
  have ht := Finset.sum_le_sum (s := Finset.range T) (fun t _ => hstep t)
  rw [Finset.sum_range_sub F] at ht
  dsimp only [F] at ht
  linarith only [ht]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
