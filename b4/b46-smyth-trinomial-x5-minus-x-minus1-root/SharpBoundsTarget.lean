import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Dominant Positive Root α₅ ≤ C of Selmer's Irreducible Non-Reciprocal Quintic x⁵ − x − 1 = 0 (`unique r > 1 with r^5 - r - 1 = 0 : r <= C  (6/5 -> sharp 1.167303978...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ r ^ 5 - r - 1 = 0 ∧ r ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1167303978261419/1000000000000000) := by
  let f : ℝ → ℝ := fun x => x^5 - x - 1
  have signL : f (583651989130709/500000000000000) ≤ 0 := by norm_num [f]
  have signR : 0 ≤ f (1167303978261419/1000000000000000) := by norm_num [f]
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc (by norm_num : (583651989130709/500000000000000:ℝ) ≤ 1167303978261419/1000000000000000)
    (show ContinuousOn f _ from (show Continuous f from (((continuous_id.pow 5).sub continuous_id).sub continuous_const)).continuousOn) (show (0:ℝ) ∈ Set.Icc (f (583651989130709/500000000000000)) (f (1167303978261419/1000000000000000)) from ⟨signL,signR⟩)
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num : (1:ℝ)<583651989130709/500000000000000) hx.1
  exact ⟨x,hx1,hzero,hx.2⟩
end SharpBounds

#print axioms SharpBounds.target_bound
