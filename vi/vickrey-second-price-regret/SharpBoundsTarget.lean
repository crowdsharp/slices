import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Single-Item Second-Price Vickrey Auction Untruthful Gain Ceiling (`vickrey-second-price-regret`):
    Exact zero strategic-manipulation gain C = 0 in Vickrey's second-price auction. -/
def VickreySecondPriceRegretBound (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (v b B : ℝ),
    (if B < b then v - B else 0) - (if B < v then v - B else 0) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : VickreySecondPriceRegretBound (0) := by
  refine ⟨le_rfl,?_⟩
  intro v b B
  split_ifs <;> linarith
end SharpBounds

#print axioms SharpBounds.target_bound
