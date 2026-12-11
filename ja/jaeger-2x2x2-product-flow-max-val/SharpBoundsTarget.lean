import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Jaeger (2-Flow × 2-Flow × 2-Flow) 3-Tree Mixed-Radix Maximum Flow Magnitude (|4a + 2b + c| ≤ C) (`jaeger-2x2x2-product-flow-max-val`):
    Exact sharp maximum flow magnitude C = 7 (nowhere-zero 8-flow) from three covering 2-flows. -/
def Jaeger2x2x2ProductFlowMaxValBound (C : ℝ) : Prop :=
  ∀ (a b c : ℤ),
    |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    (4 * a + 2 * b + c ≠ 0) ∧ (((|4 * a + 2 * b + c| : ℤ) : ℝ) ≤ C)

end SharpBounds

namespace SharpBounds
theorem target_bound : Jaeger2x2x2ProductFlowMaxValBound (7) := by
  intro a b c ha hb hc hn
  obtain ⟨a₁,a₂⟩ := abs_le.mp ha
  obtain ⟨b₁,b₂⟩ := abs_le.mp hb
  obtain ⟨c₁,c₂⟩ := abs_le.mp hc
  refine ⟨by omega,?_⟩
  exact_mod_cast (show |4*a+2*b+c| ≤ (7:ℤ) by apply abs_le.mpr; constructor <;> omega)
end SharpBounds

#print axioms SharpBounds.target_bound
