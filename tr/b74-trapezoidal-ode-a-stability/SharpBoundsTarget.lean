import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Crank–Nicolson A-stability on `z ≤ 0`: `|(1 + z/2) / (1 - z/2)| ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ z : ℝ, z ≤ 0 → |(1 + z / 2) / (1 - z / 2)| ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro z hz
  have hd : 0 < 1-z/2 := by linarith only [hz]
  rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
  exact ⟨by linarith only [hz], by linarith only [hz]⟩

end SharpBounds

#print axioms SharpBounds.target_bound
