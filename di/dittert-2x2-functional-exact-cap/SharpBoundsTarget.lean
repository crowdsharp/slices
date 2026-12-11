import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact 2×2 Dittert Functional Supremum (max_{A ≥ 0, ∑ A_{ij} = 2} Φ₂(A) = 3/2) (`dittert-2x2-functional-exact-cap`):
    Smallest constant C ≥ 3/2 bounding (a+b)(c+d) + (a+c)(b+d) − (ad + bc) ≤ C across all a, b, c, d ≥ 0 with a + b + c + d = 2. -/
def Dittert2x2FunctionalExactCap (C : ℝ) : Prop :=
  0 < C ∧
  ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a + b + c + d = 2 →
    (a + b) * (c + d) + (a + c) * (b + d) - (a * d + b * c) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : Dittert2x2FunctionalExactCap (3/2) := by
  refine ⟨by norm_num,?_⟩
  intro a b c d _ _ _ _ sum
  obtain rfl : d=2-a-b-c := by linarith
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),sq_nonneg (2*a+b+c-2),sq_nonneg (a+2*b+c-2),sq_nonneg (a+b+2*c-2)]
end SharpBounds

#print axioms SharpBounds.target_bound
