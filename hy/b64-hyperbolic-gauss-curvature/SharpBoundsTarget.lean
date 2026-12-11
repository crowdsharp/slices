import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Poincaré disk conformal curvature identity: for `0 ≤ r < 1`, `-(4 / (1 - r^2)^2) / (2 / (1 - r^2))^2 ≤ C` (`C = -1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 →
    -(4 / (1 - r ^ 2) ^ 2) / ((2 / (1 - r ^ 2)) ^ 2) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (-1) := by
  intro r hr h1
  have hsq : r^2<1 := by nlinarith only [mul_pos (sub_pos.mpr h1) (show 0<1+r by linarith)]
  apply le_of_eq
  field_simp [sub_ne_zero.mpr hsq.ne'] <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
