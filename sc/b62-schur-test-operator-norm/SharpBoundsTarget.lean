import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Schur test for 2×2 nonnegative kernels: `||Ax||_2^2 ≤ C * R * S * ||x||_2^2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c d x y R S : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    a + b ≤ R → c + d ≤ R → a + c ≤ S → b + d ≤ S →
    (a * x + b * y) ^ 2 + (c * x + d * y) ^ 2 ≤ C * R * S * (x ^ 2 + y ^ 2)

end SharpBounds

namespace SharpBounds
private theorem nonneg_row (a b x y : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (a*x+b*y)^2 ≤ (a+b)*(a*x^2+b*y^2) := by
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]

theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro a b c d x y R S ha hb hc hd hr₁ hr₂ hs₁ hs₂
  have hR : 0≤R := by linarith
  rw [one_mul]
  calc
    _ ≤ (a+b)*(a*x^2+b*y^2)+(c+d)*(c*x^2+d*y^2) :=
      add_le_add (nonneg_row a b x y ha hb) (nonneg_row c d x y hc hd)
    _ ≤ R*(a*x^2+b*y^2)+R*(c*x^2+d*y^2) :=
      add_le_add (mul_le_mul_of_nonneg_right hr₁ (by positivity))
        (mul_le_mul_of_nonneg_right hr₂ (by positivity))
    _ = R*((a+c)*x^2+(b+d)*y^2) := by ring
    _ ≤ R*(S*x^2+S*y^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hs₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hs₂ (sq_nonneg _))) hR
    _ = _ := by ring
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
