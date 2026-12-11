import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Discrete cyclic 2-point Young convolution inequality: `(k0*x0 + k1*x1)^2 + (k0*x1 + k1*x0)^2 ≤ C * (|k0|+|k1|)^2 * (x0^2 + x1^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ k0 k1 x0 x1 : ℝ,
    (k0 * x0 + k1 * x1) ^ 2 + (k0 * x1 + k1 * x0) ^ 2 ≤ C * (|k0| + |k1|) ^ 2 * (x0 ^ 2 + x1 ^ 2)

end SharpBounds

namespace SharpBounds
private theorem signed_row (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (|a|+|b|)*(|a| * x^2+|b| * y^2) := by
  have he : |a*x+b*y| ≤ |a| * |x|+|b| * |y| := by
    simpa only [abs_mul] using abs_add_le (a*x) (b*y)
  have hq := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hq
  have hquad : (|a| * |x|+|b| * |y|)^2 ≤ (|a|+|b|)*(|a| * |x|^2+|b| * |y|^2) := by
    nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg b)) (sq_nonneg (|x|-|y|))]
  rw [sq_abs x,sq_abs y] at hquad
  exact hq.trans hquad

theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro a b x y
  rw [one_mul]
  calc
    _ ≤ (|a|+|b|)*(|a| * x^2+|b| * y^2)+(|a|+|b|)*(|a| * y^2+|b| * x^2) :=
      add_le_add (signed_row a b x y) (signed_row a b y x)
    _ = _ := by ring
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
