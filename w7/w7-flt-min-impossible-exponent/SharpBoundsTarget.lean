import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Smallest Exponent n With No Positive Integer Solutions to a^n + b^n = c^n (Exact C = 3) (`w7-flt-min-impossible-exponent`):
    Fermat's Last Theorem (Wiles–Taylor 1995) proves no solutions exist for any n ≥ 3, while n = 2 has 3² + 4² = 5². -/
def target_pred (C : ℝ) : Prop := (3 : ℝ) ≤ C ∧ C ≤ 3

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := ⟨le_rfl, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
