import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Bonnet–Myers diameter threshold at `κ = 1`: `π / √κ ≤ C` (`C = π`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ κ : ℝ, 1 ≤ κ → Real.pi / Real.sqrt κ ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1570796326794897/500000000000000) := by
  intro k hk
  have hs : 1≤Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk
  exact (div_le_self Real.pi_pos.le hs).trans (by linarith only [Real.pi_lt_d20])
end SharpBounds

#print axioms SharpBounds.target_bound
