import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Quadratic Popoviciu Deficit Coefficient (Exact C = 1/6) (`w7-popoviciu-quadratic-coeff`):
    For f(t) = t², Popoviciu's gap equals exactly (1/6)((x−y)² + (y−z)² + (z−x)²). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 1 / 6 ∧ ∀ (x y z : ℝ),
    C * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) ≤
    x ^ 2 + y ^ 2 + z ^ 2 + 3 * ((x + y + z) / 3) ^ 2 -
    2 * (((x + y) / 2) ^ 2 + ((y + z) / 2) ^ 2 + ((z + x) / 2) ^ 2)

end SharpBounds

namespace SharpBounds

theorem exactQuadraticDeficit (x y z : ℝ) :
    ((x-y)^2+(y-z)^2+(z-x)^2)/6 =
      x^2+y^2+z^2+3*((x+y+z)/3)^2 -
      2*(((x+y)/2)^2+((y+z)/2)^2+((z+x)/2)^2) := by ring

theorem target_bound : target_pred (1 / 6 : ℝ) := by
  refine ⟨le_rfl,?_⟩
  intro x y z
  rw [← exactQuadraticDeficit]
  apply le_of_eq
  ring

end SharpBounds

#print axioms SharpBounds.target_bound
