import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Exact Pisot–Salem Quadratic Mahler Measure M(x² − 3x + 1) = (3 + √5)/2 ≥ C (`max{r > 1 : r^2 - 3*r + 1 = 0} >= C  (5/2 = 2.50 -> sharp (3 + sqrt(5))/2 = 2.61803399...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ r ^ 2 - 3 * r + 1 = 0 ∧ C ≤ r

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1309016994374947/500000000000000) := by
  let f : ℝ → ℝ := fun x => x^2 - 3*x + 1
  have signL : f (1309016994374947/500000000000000) ≤ 0 := by norm_num [f]
  have signR : 0 ≤ f (523606797749979/200000000000000) := by norm_num [f]
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc (by norm_num : (1309016994374947/500000000000000:ℝ) ≤ 523606797749979/200000000000000)
    (show ContinuousOn f _ from (show Continuous f from (((continuous_id.pow 2).sub (continuous_const.mul continuous_id)).add continuous_const)).continuousOn) (show (0:ℝ) ∈ Set.Icc (f (1309016994374947/500000000000000)) (f (523606797749979/200000000000000)) from ⟨signL,signR⟩)
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num : (1:ℝ)<1309016994374947/500000000000000) hx.1
  exact ⟨x,hx1,hzero,hx.1⟩
end SharpBounds

#print axioms SharpBounds.target_bound
