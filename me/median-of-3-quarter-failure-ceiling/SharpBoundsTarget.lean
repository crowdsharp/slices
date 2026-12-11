import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3-Block Median-of-Means Failure Ceiling at Block Error p ≤ 1/4 (3p²(1−p) + p³ ≤ C) (`median-of-3-quarter-failure-ceiling`):
    Exact sharp failure probability ceiling C = 11/64 for a 3-block median-of-means estimator with per-block error p <= 1/4. -/
def MedianOf3QuarterFailureCeilingBound (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ (1 / 4 : ℝ) →
    3 * (p ^ 2) * (1 - p) + (p ^ 3) ≤ C

end SharpBounds

namespace SharpBounds
private theorem majorityTail {p : ℝ} (hp : 0≤p) (h : p≤1/4) :
    3*p^2*(1-p)+p^3≤5/32 := by
  have hq : 0≤5/8+p*(5/2-2*p) := add_nonneg (by norm_num) (mul_nonneg hp (by linarith))
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hq]

theorem target_bound : MedianOf3QuarterFailureCeilingBound (5/32) := by
  intro p hp h
  exact majorityTail hp h
end SharpBounds

#print axioms SharpBounds.target_bound
