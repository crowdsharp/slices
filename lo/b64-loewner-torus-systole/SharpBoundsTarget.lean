import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Flat-torus core of Loewner's systolic inequality: for reduced lattice `u = (1, 0)`, `v = (x, y)` with `|x| ≤ 1/2`, `x^2 + y^2 ≥ 1`, `y > 0`,
    `1 / y ≤ C` (`C = 2 / √3 ≈ 1.154701`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y : ℝ, -((1 : ℝ) / 2) ≤ x → x ≤ (1 : ℝ) / 2 → 1 ≤ x ^ 2 + y ^ 2 → 0 < y →
    1 / y ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (288675134594813/250000000000000) := by
  refine ⟨by norm_num,?_⟩
  intro x y hx hx' h hy
  apply (div_le_iff₀ hy).2
  have hy2 : 3/4 ≤ y^2 := by nlinarith only [h,mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ x+1/2 by linarith)]
  by_contra! hb
  have h2 := mul_self_lt_mul_self (show 0≤(288675134594813/250000000000000:ℝ)*y by positivity) hb
  nlinarith only [h2,hy2]
end SharpBounds

#print axioms SharpBounds.target_bound
