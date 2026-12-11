import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Ramaré Identity Prime-Divisor Reciprocal Weight Floor (1 / ω_P(n) ≤ C = 1) (`ramare-prime-weight-positive`):
    Certifies the exact upper bound 1 on the Ramaré reciprocal prime-count weight 1/ω_P(n) for integers with at least one prime factor in P. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ w : ℕ, 1 ≤ w → (1 : ℝ) / (w : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro w hw
  have hw0 : (0:ℝ) < w := by exact_mod_cast (show 0<w by omega)
  exact (div_le_one hw0).2 (by exact_mod_cast hw)
end SharpBounds

#print axioms SharpBounds.target_bound
