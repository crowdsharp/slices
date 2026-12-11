import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for the Dominant Real Root / Mahler Measure of `Lehmer L_10`:
    existence of `r > 1` with `r ≤ C` that is a root of `r^10 + r^9 - r^7 - r^6 - r^5 - r^4 - r^3 + r + 1 = 0`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ r ≤ C ∧ (r^10 + r^9 - r^7 - r^6 - r^5 - r^4 - r^3 + r + 1) = 0

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (58814040913/50000000000) := by
  let f := fun r : ℝ => r^10 + r^9 - r^7 - r^6 - r^5 - r^4 - r^3 + r + 1
  have hc : Continuous f := (((((((((continuous_id.pow 10).add (continuous_id.pow 9)).sub (continuous_id.pow 7)).sub (continuous_id.pow 6)).sub (continuous_id.pow 5)).sub (continuous_id.pow 4)).sub (continuous_id.pow 3)).add continuous_id).add continuous_const)
  have iv := intermediate_value_Icc (f:=f) (by norm_num : (101/100:ℝ) ≤ 58814040913/50000000000) hc.continuousOn
  obtain ⟨r,hr,he⟩ := iv (show (0:ℝ) ∈ Set.Icc (f (101/100)) (f (58814040913/50000000000)) from ⟨by norm_num [f],by norm_num [f]⟩)
  exact ⟨r,lt_of_lt_of_le (by norm_num : (1:ℝ) < 101/100) hr.1,hr.2,he⟩
end SharpBounds

#print axioms SharpBounds.target_bound
