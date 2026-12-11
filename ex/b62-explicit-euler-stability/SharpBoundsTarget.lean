import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Forward Euler real stability interval `[-C, 0]`: `∀ z ∈ [-C, 0], |1 + z| ≤ 1` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ z : ℝ, -C ≤ z → z ≤ 0 → |1 + z| ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro z hlo hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
