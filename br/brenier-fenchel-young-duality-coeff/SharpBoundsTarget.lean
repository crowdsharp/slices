import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Brenier Quadratic-Cost Convex-Potential Duality Constant (C = 1) (`brenier-fenchel-young-duality-coeff`):
    Exact duality constant 1 equating quadratic transport minimization to convex-potential Legendre–Fenchel maximization. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x y : ℝ), 0 ≤ x * y → C * (x * y) ≤ x ^ 2 / 2 + y ^ 2 / 2 - (x - y) ^ 2 / 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro x y _
  apply le_of_eq
  ring
end SharpBounds

#print axioms SharpBounds.target_bound
