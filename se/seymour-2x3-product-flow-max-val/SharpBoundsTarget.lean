import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Seymour (2-Flow × 3-Flow) Mixed-Radix Maximum Integer Flow Magnitude (|g(e)| ≤ C) (`seymour-2x3-product-flow-max-val`):
    Exact sharp maximum flow value C = 5 (nowhere-zero 6-flow) obtained by combining a 2-flow and 3-flow. -/
def Seymour2x3ProductFlowMaxValBound (C : ℝ) : Prop :=
  ∀ (a b : ℤ),
    |a| ≤ 1 → |b| ≤ 2 → (a ≠ 0 ∨ b ≠ 0) →
    (3 * a + b ≠ 0) ∧ (((|3 * a + b| : ℤ) : ℝ) ≤ C)

end SharpBounds

namespace SharpBounds
theorem target_bound : Seymour2x3ProductFlowMaxValBound (5) := by
  intro a b ha hb hn
  obtain ⟨a₁,a₂⟩ := abs_le.mp ha
  obtain ⟨b₁,b₂⟩ := abs_le.mp hb
  refine ⟨by omega,?_⟩
  exact_mod_cast (show |3*a+b| ≤ (5:ℤ) by apply abs_le.mpr; constructor <;> omega)
end SharpBounds

#print axioms SharpBounds.target_bound
