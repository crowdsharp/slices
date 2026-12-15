import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-lqr-riccati-cost-idx121-a1d2-r3-p10` — Control Theory · Discrete Algebraic Riccati (LQR)):
    Discrete Algebraic Riccati Optimal LQR Cost Constant (Plant a = 1/2, q = 245/26, r = 3).
    Exact Discrete Algebraic Riccati fixed point P* = 10 for linear dynamics x_{t+1} = (1/2)x_t + u_t with stage weights q = 245/26, r = 3, improving the myopic 1-step lower bound q = 245/26. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (T : ℕ) (x u : ℕ → ℝ),
    (∀ t : ℕ, x (t + 1) = ((1 : ℝ) / (2 : ℝ)) * x t + u t) →
    C * (x 0) ^ 2 ≤
      (∑ t ∈ Finset.range T, (((245 : ℝ) / (26 : ℝ)) * (x t) ^ 2 + (3 : ℝ) * (u t) ^ 2)) + (10 : ℝ) * (x T) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (10 : ℝ) := by
  intro T x u hdyn
  have step (t : ℕ) :
      (10 : ℝ)*(x t)^2 ≤ (245/26 : ℝ)*(x t)^2 + (3 : ℝ)*(u t)^2 + (10 : ℝ)*(x (t+1))^2 := by
    rw [hdyn t]
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 13)
      (sq_nonneg (u t + (5/13 : ℝ)*x t))
    nlinarith only [h]
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, step T]

theorem upper_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : C ≤ (10 : ℝ) := by
  have h := hc 0 (fun _ => (1 : ℝ)) (fun _ => (1/2 : ℝ)) (by intro t; norm_num)
  norm_num at h
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
