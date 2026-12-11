import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Certified upper bound `C` on the minimal degree-4 Salem number `α > 1` solving `α⁴ - α³ - α² - α + 1 = 0`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ α : ℝ, 1 < α ∧ α ≤ C ∧ α ^ 4 - α ^ 3 - α ^ 2 - α + 1 = 0

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1722083805739043/1000000000000000) := by
  let f : ℝ → ℝ := fun x => x^4 - x^3 - x^2 - x + 1
  have signL : f (861041902869521/500000000000000) ≤ 0 := by norm_num [f]
  have signR : 0 ≤ f (1722083805739043/1000000000000000) := by norm_num [f]
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc (by norm_num : (861041902869521/500000000000000:ℝ) ≤ 1722083805739043/1000000000000000)
    (show ContinuousOn f _ by dsimp [f]; fun_prop) (show (0:ℝ) ∈ Set.Icc (f (861041902869521/500000000000000)) (f (1722083805739043/1000000000000000)) from ⟨signL,signR⟩)
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num : (1:ℝ)<861041902869521/500000000000000) hx.1
  exact ⟨x,hx1,hx.2,hzero⟩
end SharpBounds

#print axioms SharpBounds.target_bound
