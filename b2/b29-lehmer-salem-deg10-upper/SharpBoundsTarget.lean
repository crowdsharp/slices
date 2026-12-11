import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Certified upper bound `C` on the real root `α > 1` of Lehmer's degree-10 polynomial `L₁₀(x)`. -/
def target_pred (C : ℝ) : Prop :=
  let L10 : ℝ → ℝ := fun x => x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1
  ∃ α : ℝ, 1 < α ∧ α ≤ C ∧ L10 α = 0

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (588140409129959/500000000000000) := by
  let f : ℝ → ℝ := fun x => x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1
  have signL : f (1176280818259917/1000000000000000) ≤ 0 := by norm_num [f]
  have signR : 0 ≤ f (588140409129959/500000000000000) := by norm_num [f]
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc (by norm_num : (1176280818259917/1000000000000000:ℝ) ≤ 588140409129959/500000000000000)
    (show ContinuousOn f _ from (show Continuous f from (((((((((continuous_id.pow 10).add (continuous_id.pow 9)).sub (continuous_id.pow 7)).sub (continuous_id.pow 6)).sub (continuous_id.pow 5)).sub (continuous_id.pow 4)).sub (continuous_id.pow 3)).add continuous_id).add continuous_const)).continuousOn) (show (0:ℝ) ∈ Set.Icc (f (1176280818259917/1000000000000000)) (f (588140409129959/500000000000000)) from ⟨signL,signR⟩)
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num : (1:ℝ)<1176280818259917/1000000000000000) hx.1
  exact ⟨x,hx1,hx.2,hzero⟩
end SharpBounds

#print axioms SharpBounds.target_bound
