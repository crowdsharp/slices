import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Discrete 1D Dirichlet Poincaré eigenvalue on 3 interior nodes (`C = 2 - √2 ≈ 0.585786`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x1 x2 x3 : ℝ,
    C * (x1^2 + x2^2 + x3^2) ≤ x1^2 + (x2 - x1)^2 + (x3 - x2)^2 + x3^2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (585786437/1000000000 : ℝ) := by
  intro a b c
  let s := Real.sqrt (2:ℝ)
  have hs : 0<s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s^2=2 := Real.sq_sqrt (by norm_num)
  have hsupper : s ≤ (1414213563/1000000000:ℝ) :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hsum : 0≤a^2+b^2+c^2 := by positivity
  have hQ : 2*b*(a+c) ≤ s*(a^2+b^2+c^2) := by
    refine le_of_mul_le_mul_left ?_ hs
    have h2 := congrArg (fun t : ℝ => t*(a^2+b^2+c^2)) hs2
    nlinarith only [h2,sq_nonneg (a+c-s*b),sq_nonneg (a-c),
      congrArg (fun t : ℝ => t*b^2) hs2]
  have hcoef : (585786437/1000000000:ℝ) ≤ 2-s := by linarith
  calc
    _ ≤ (2-s)*(a^2+b^2+c^2) := mul_le_mul_of_nonneg_right hcoef hsum
    _ ≤ _ := by nlinarith only [hQ]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
