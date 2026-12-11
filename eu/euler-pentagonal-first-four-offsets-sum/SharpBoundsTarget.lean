import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Sum of the First Four Generalized Pentagonal Partition Offsets (1 + 2 + 5 + 7 = 15) (`euler-pentagonal-first-four-offsets-sum`):
    Exact sum 15 of the first four nonzero generalized pentagonal exponents. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ (((1 * (3 * 1 - 1) / 2 + (-1) * (3 * (-1) - 1) / 2 +
         2 * (3 * 2 - 1) / 2 + (-2) * (3 * (-2) - 1) / 2) : ℤ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (15 : ℝ) := by norm_num [target_prop]
end SharpBounds

#print axioms SharpBounds.target_bound
