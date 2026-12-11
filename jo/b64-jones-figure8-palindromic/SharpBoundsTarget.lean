import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Figure-eight knot Jones polynomial symmetry `|V(t) - V(1/t)| ≤ C` for all `t ≠ 0` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ t : ℝ, t ≠ 0 →
    let V := fun x : ℝ => x ^ (-2 : ℤ) - x ^ (-1 : ℤ) + 1 - x + x ^ 2
    |V t - V (1 / t)| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0) := by
  intro t ht
  dsimp only
  apply le_of_eq
  apply abs_eq_zero.mpr
  field_simp [ht] <;> ring
end SharpBounds

#print axioms SharpBounds.target_bound
