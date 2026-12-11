import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Explicit Cube–Square Hall Ratio Upper Witness (|x³ − y²|² / x ≤ C; x = 5234 Gives 289/5234) (`hall-conjecture-smallest-ratio-cap`):
    Upper bound on the smallest squared Hall ratio (x³ − y²)² / x achieved by explicit integer pairs (5234³ − 378661² = 17 gives 289/5234 ≈ 0.0552; Elkies's record is ~0.00046). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ x y : ℤ, 1 ≤ x ∧ x ^ 3 ≠ y ^ 2 ∧
    (((x ^ 3 - y ^ 2 : ℤ) : ℝ) ^ 2) / (x : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (898549478883 / 1951295505593741) := by
  refine ⟨by norm_num, 5853886516781223, 447884928428402042307918, ?_, ?_, ?_⟩ <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
