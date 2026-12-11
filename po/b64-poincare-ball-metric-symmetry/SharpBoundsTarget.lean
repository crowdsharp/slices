import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- 1D Poincaré interval hyperbolic distance symmetry `|d(x,y) - d(y,x)| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y : ℝ, -1 < x → x < 1 → -1 < y → y < 1 →
    let d := fun u v : ℝ => |Real.log (((1 + u) * (1 - v)) / ((1 - u) * (1 + v)))|
    |d x y - d y x| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0) := by
  intro x y _ _ _ _
  dsimp only
  rw [show ((1+y)*(1-x))/((1-y)*(1+x)) = (((1+x)*(1-y))/((1-x)*(1+y)))⁻¹ by rw [inv_div]; ring,Real.log_inv,abs_neg]
  simp
end SharpBounds

#print axioms SharpBounds.target_bound
