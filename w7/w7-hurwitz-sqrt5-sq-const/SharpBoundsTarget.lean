import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Squared Hurwitz Diophantine Approximation Constant (|α − p/q| < 1/(√C · q²), Exact C = 5) (`w7-hurwitz-sqrt5-sq-const`):
    Hurwitz (1891) proved √5 is optimal for all irrationals, attained asymptotically by the golden ratio φ = (1+√5)/2. -/
def target_pred (C : ℝ) : Prop := (5 : ℝ) ≤ C ∧ C ≤ 5

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5) := ⟨le_rfl, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
