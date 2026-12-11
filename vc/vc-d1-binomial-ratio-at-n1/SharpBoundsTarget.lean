import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Binomial Prefix Sum d = n Ratio Ceiling (∑_{k≤d} C(d, k) / 2^d ≤ C) (`vc-d1-binomial-ratio-at-n1`):
    Exact ratio C = 1 for full-cube binomial sum ∑_{k=0}^d C(d, k) <= C * 2^d. -/
def VcD1BinomialRatioAtN1Bound (C : ℝ) : Prop :=
  ∀ d : ℕ, (∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ)) ≤ C * ((2 : ℝ) ^ d)

end SharpBounds

namespace SharpBounds
theorem target_bound : VcD1BinomialRatioAtN1Bound (1) := by
  intro d
  rw [one_mul,←Nat.cast_sum,Nat.sum_range_choose]
  simp
end SharpBounds

#print axioms SharpBounds.target_bound
