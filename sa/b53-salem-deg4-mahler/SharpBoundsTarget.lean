import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

namespace SharpBounds

/-- Airtight Mathlib-bound spec for the Dominant Real Root / Mahler Measure of `Degree-4 Salem`:
    existence of `r > 1` with `r ≤ C` that is a root of `r^4 - r^3 - r^2 - r + 1 = 0`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ r ≤ C ∧ (r^4 - r^3 - r^2 - r + 1) = 0

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (17220838057391/10000000000000) := by
  let f := fun r : ℝ => r^4 - r^3 - r^2 - r + 1
  have iv := intermediate_value_Icc (f:=f) (by norm_num : (101/100:ℝ) ≤ 17220838057391/10000000000000) (by fun_prop)
  obtain ⟨r,hr,he⟩ := iv (show (0:ℝ) ∈ Set.Icc (f (101/100)) (f (17220838057391/10000000000000)) from ⟨by norm_num [f],by norm_num [f]⟩)
  exact ⟨r,lt_of_lt_of_le (by norm_num : (1:ℝ) < 101/100) hr.1,hr.2,he⟩
end SharpBounds

#print axioms SharpBounds.target_bound
