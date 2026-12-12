import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Mann's density bound dominates Schnirelmann's: `α + β - α*β ≤ C * min 1 (α + β)` on `[0, 1]²` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a + b - a * b ≤ C * min 1 (a + b)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro a b ha ha' hb hb'
  rw [one_mul,le_min_iff]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
  · linarith only [mul_nonneg ha hb]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
