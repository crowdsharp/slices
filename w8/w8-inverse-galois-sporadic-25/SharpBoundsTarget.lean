import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Sporadic Simple Groups Realized Over ℚ (C out of 26, Currently C = 25 — Only M₂₃ Open!) (`w8-inverse-galois-sporadic-25`):
    25 of the 26 sporadic finite simple groups (including the Monster) are realized over ℚ; only the Mathieu group M₂₃ remains open. -/
def target_pred (C : ℝ) : Prop := (25 : ℝ) ≤ C ∧ C ≤ 26

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (25 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
