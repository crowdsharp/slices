import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Planar graph average degree bound `< 6`: `E ≤ 3*V - 6 → 2*E / V ≤ C` (`C = 6`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ V E : ℝ, 3 ≤ V → E ≤ 3 * V - 6 → (2 * E) / V ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (6) := by
  refine ⟨by norm_num, ?_⟩
  intro V E hV h
  apply (div_le_iff₀ (by linarith : 0<V)).2
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
