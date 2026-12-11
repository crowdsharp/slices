import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for the Dominant Real Root / Mahler Measure of `Degree-6 Salem`:
    existence of `r > 1` with `r ≤ C` that is a root of `r^6 - r^4 - r^3 - r^2 + 1 = 0`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ r ≤ C ∧ (r^6 - r^4 - r^3 - r^2 + 1) = 0

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (14012683679399/10000000000000) := by
  let f := fun r : ℝ => r^6 - r^4 - r^3 - r^2 + 1
  have hc : Continuous f := (((((continuous_id.pow 6).sub (continuous_id.pow 4)).sub (continuous_id.pow 3)).sub (continuous_id.pow 2)).add continuous_const)
  have iv := intermediate_value_Icc (f:=f) (by norm_num : (101/100:ℝ) ≤ 14012683679399/10000000000000) hc.continuousOn
  obtain ⟨r,hr,he⟩ := iv (show (0:ℝ) ∈ Set.Icc (f (101/100)) (f (14012683679399/10000000000000)) from ⟨by norm_num [f],by norm_num [f]⟩)
  exact ⟨r,lt_of_lt_of_le (by norm_num : (1:ℝ) < 101/100) hr.1,hr.2,he⟩
end SharpBounds

#print axioms SharpBounds.target_bound
