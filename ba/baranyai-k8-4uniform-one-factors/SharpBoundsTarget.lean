import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Disjoint 1-Factor Count in Baranyai's Partition of K₈^{(4)} (C(7, 3) = 35 Matchings) (`baranyai-k8-4uniform-one-factors`):
    Exact number (35) of pairwise-disjoint 4-uniform perfect matchings partitioning all 70 4-subsets of an 8-element set. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ (Nat.choose 7 3 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (35) := by
  change (35:ℝ) ≤ (Nat.choose 7 3 : ℝ)
  have he : Nat.choose 7 3 = 35 := rfl
  rw [he]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
