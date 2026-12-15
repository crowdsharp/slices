import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-lqr-riccati-cost-idx141-a1d2-r4-p14` — Control Theory · Discrete Algebraic Riccati (LQR)):
    Discrete Algebraic Riccati Optimal LQR Cost Constant (Plant a = 1/2, q = 119/9, r = 4).
    Exact Discrete Algebraic Riccati fixed point P* = 14 for linear dynamics x_{t+1} = (1/2)x_t + u_t with stage weights q = 119/9, r = 4, improving the myopic 1-step lower bound q = 119/9. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (T : ℕ) (x u : ℕ → ℝ),
    (∀ t : ℕ, x (t + 1) = ((1 : ℝ) / (2 : ℝ)) * x t + u t) →
    C * (x 0) ^ 2 ≤
      (∑ t ∈ Finset.range T, (((119 : ℝ) / (9 : ℝ)) * (x t) ^ 2 + (4 : ℝ) * (u t) ^ 2)) + (14 : ℝ) * (x T) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (14 : ℝ) := by
  intro T x u hdyn
  have step (t : ℕ) :
      (14 : ℝ)*(x t)^2 ≤ (119/9 : ℝ)*(x t)^2 + (4 : ℝ)*(u t)^2 + (14 : ℝ)*(x (t+1))^2 := by
    rw [hdyn t]
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 18)
      (sq_nonneg (u t + (7/18 : ℝ)*x t))
    nlinarith only [h]
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, step T]

theorem upper_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : C ≤ (14 : ℝ) := by
  have h := hc 0 (fun _ => (1 : ℝ)) (fun _ => (1/2 : ℝ)) (by intro t; norm_num)
  norm_num at h
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
